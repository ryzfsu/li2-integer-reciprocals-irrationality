/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082F00U : Rat := ((14543501996229120909501 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082F00LogArgument : Rat := ((212375623247784303634881254119162565432069001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082F00AtanArgument : Rat := ((4847833998743040303167 : Rat) / 309510892550000000000)
theorem q11EdgeS002G025082F00U_exact : q11EdgeS002G025082X + frequencyEdge 0 = q11EdgeS002G025082F00U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 2 + (1 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (14543501996229120909501 : Int) * 5032881635875131245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G025082X + frequencyEdge 0) = N3.frac (14543501996229120909501) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082F00U = N3.frac (14543501996229120909501) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14543501996229120909501 : Int) * 5032881635875131245000 = (14543501996229120909501 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X + frequencyEdge 0) = q11EdgeS002G025082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082F00LogArgument_exact : q11EdgeS002G025082F00U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082F00LogArgument := by
  have hBridge1 : q11EdgeS002G025082F00U = N3.frac (14543501996229120909501) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14543501996229120909501 : Int) * (14543501996229120909501 : Int) * (25329897560729137168116225845975250025000000 : Int) = (211513450314320424825358754119162565432069001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082F00U * q11EdgeS002G025082F00U) = N3.frac (211513450314320424825358754119162565432069001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00U ^ 2) = (q11EdgeS002G025082F00U * q11EdgeS002G025082F00U) := pow_two q11EdgeS002G025082F00U
  have hBridge8 : (q11EdgeS002G025082F00U ^ 2) = N3.frac (211513450314320424825358754119162565432069001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211513450314320424825358754119162565432069001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (212375623247784303634881254119162565432069001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082F00U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (212375623247784303634881254119162565432069001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082F00LogArgument = N3.frac (212375623247784303634881254119162565432069001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212375623247784303634881254119162565432069001 : Int) * 25329897560729137168116225845975250025000000 = (212375623247784303634881254119162565432069001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082F00U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082F00AtanArgument_exact : q11EdgeS002G025082F00U / q11EdgeS002G025082Y = q11EdgeS002G025082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G025082F00U = N3.frac (14543501996229120909501) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14543501996229120909501 : Int) * 4395529812991381 * (309510892550000000000 : Int) = (4847833998743040303167 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082F00U / q11EdgeS002G025082Y) = N3.frac (4847833998743040303167) (309510892550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082F00AtanArgument = N3.frac (4847833998743040303167) (309510892550000000000) := rfl
  have hInt10 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4847833998743040303167 : Int) * 309510892550000000000 = (4847833998743040303167 : Int) * 309510892550000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082F00U / q11EdgeS002G025082Y) = q11EdgeS002G025082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082F00LogK : Int := 3
def q11EdgeS002G025082F00LogDown : Rat := ((1152341154643 : Rat) / 1099511627776)
def q11EdgeS002G025082F00LogUp : Rat := ((288085288661 : Rat) / 274877906944)
def q11EdgeS002G025082F00LogY : Rat := ((52829526867 : Rat) / 2251852782419)
theorem q11EdgeS002G025082F00LogK_exact : logRed q11EdgeS002G025082F00LogArgument = q11EdgeS002G025082F00LogK := by
  have hBridge1 : q11EdgeS002G025082F00LogArgument = N3.frac (212375623247784303634881254119162565432069001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10147997522943966657962658365237945446068999 : Int) * 212375623247784303634881254119162565432069001 + (85084722253024294471473275247124712104208671 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082F00LogArgument.num = (212375623247784303634881254119162565432069001 : Int) ∧ q11EdgeS002G025082F00LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-10147997522943966657962658365237945446068999) (85084722253024294471473275247124712104208671) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212375623247784303634881254119162565432069001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212375623247784303634881254119162565432069001 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212375623247784303634881254119162565432069001 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202639180485833097344929806767802000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212375623247784303634881254119162565432069001 : Int) * 1 * (202639180485833097344929806767802000200000000 : Int) = (212375623247784303634881254119162565432069001 : Int) * 25329897560729137168116225845975250025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082F00LogArgument / pow2z (3 : Int)) = N3.frac (212375623247784303634881254119162565432069001) (202639180485833097344929806767802000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202639180485833097344929806767802000200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202639180485833097344929806767802000199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212375623247784303634881254119162565432069001 : Int) * 3 ≤ (4 : Int) * 202639180485833097344929806767802000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173429852199979478475075464713720304503792997 rfl
  have hBridge42 : (q11EdgeS002G025082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202639180485833097344929806767802000200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202639180485833097344929806767802000199999999 rfl
  have hInt45 : (2 : Int) * 202639180485833097344929806767802000200000000 ≤ (212375623247784303634881254119162565432069001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231848508771686716214784148821883695896207003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G025082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212375623247784303634881254119162565432069001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G025082F00LogDown_exact : rdn (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK) = q11EdgeS002G025082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogArgument = N3.frac (212375623247784303634881254119162565432069001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202639180485833097344929806767802000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212375623247784303634881254119162565432069001 : Int) * 1 * (202639180485833097344929806767802000200000000 : Int) = (212375623247784303634881254119162565432069001 : Int) * 25329897560729137168116225845975250025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK) = N3.frac (212375623247784303634881254119162565432069001) (202639180485833097344929806767802000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202639180485833097344929806767802000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152341154643 : Int) * 202639180485833097344929806767802000200000000 ≤ (212375623247784303634881254119162565432069001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157642376689490116432904686505379112460171776 rfl
  have hInt18 : (212375623247784303634881254119162565432069001 : Int) * 1099511627776 < ((1152341154643 : Int)+1) * 202639180485833097344929806767802000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44996803796342980912025120262422887739828223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK)) = N3.frac (1152341154643) 1099511627776 := root129_rdn_cert (1152341154643 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F00LogDown = N3.frac (1152341154643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152341154643 : Int) * 1099511627776 = (1152341154643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK)) = q11EdgeS002G025082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F00LogUp_exact : rup (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK) = q11EdgeS002G025082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogArgument = N3.frac (212375623247784303634881254119162565432069001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202639180485833097344929806767802000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212375623247784303634881254119162565432069001 : Int) * 1 * (202639180485833097344929806767802000200000000 : Int) = (212375623247784303634881254119162565432069001 : Int) * 25329897560729137168116225845975250025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK) = N3.frac (212375623247784303634881254119162565432069001) (202639180485833097344929806767802000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202639180485833097344929806767802000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152341154644 : Int)-1) * 202639180485833097344929806767802000200000000 < (212375623247784303634881254119162565432069001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157642376689490116432904686505379112460171775 rfl
  have hInt18 : (212375623247784303634881254119162565432069001 : Int) * 1099511627776 ≤ (1152341154644 : Int) * 202639180485833097344929806767802000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44996803796342980912025120262422887739828224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK)) = N3.frac (1152341154644) 1099511627776 := root129_rup_cert (1152341154644 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F00LogUp = N3.frac (288085288661) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152341154644 : Int) * 274877906944 = (288085288661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082F00LogArgument / pow2z q11EdgeS002G025082F00LogK)) = q11EdgeS002G025082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F00LogY_exact : logCoordinate q11EdgeS002G025082F00LogDown = q11EdgeS002G025082F00LogY := by
  have hBridge1 : q11EdgeS002G025082F00LogDown = N3.frac (1152341154643) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1152341154643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (52829526867 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082F00LogDown - (1 : Rat)) = N3.frac (52829526867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1152341154643 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2251852782419 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082F00LogDown + (1 : Rat)) = N3.frac (2251852782419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52829526867 : Int) * 1099511627776 * (2251852782419 : Int) = (52829526867 : Int) * 1099511627776 * (2251852782419 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082F00LogDown - (1 : Rat)) / (q11EdgeS002G025082F00LogDown + (1 : Rat))) = N3.frac (52829526867) (2251852782419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082F00LogDown = ((q11EdgeS002G025082F00LogDown - (1 : Rat)) / (q11EdgeS002G025082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082F00LogDown = N3.frac (52829526867) (2251852782419) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt23 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52829526867 : Int) * 2251852782419 = (52829526867 : Int) * 2251852782419 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082F00LogDown = q11EdgeS002G025082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082F00LogH0 : Rat := ((1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692 : Rat) / 1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385)
def q11EdgeS002G025082F00LogH1 : Rat := ((254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489 : Rat) / 763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355)
def q11EdgeS002G025082F00LogH2 : Rat := ((10043878953029593270210668957459035308027295924789429376603441536809155727712 : Rat) / 50199650904685125738735195441858369994090547637950082418156351097459207720185)
def q11EdgeS002G025082F00LogH3 : Rat := ((282968844854515927293143189380334826802048599592615 : Rat) / 1979933954275305808831860360265204789224814750687517)
def q11EdgeS002G025082F00LogH4 : Rat := ((55804369120751033383928372 : Rat) / 502013254415131023393664539)
def q11EdgeS002G025082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F00LogP1 : Rat := ((2790958908991074835689 : Rat) / 5070840953688192155491561)
def q11EdgeS002G025082F00LogP2 : Rat := ((7789451631676650747303931065159978348104721 : Rat) / 25713427977601374140673511172275386873049542216721)
def q11EdgeS002G025082F00LogP3 : Rat := ((21740039427583012874764112976688252555877204285651352009640187769 : Rat) / 130388703648532794126584923225606155828806617241428785501704808045348591481)
def q11EdgeS002G025082F00LogP4 : Rat := ((60675556722230036695865805610270889612784393644366952002211584241978045289172782487841 : Rat) / 661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841)
def q11EdgeS002G025082F00LogP5 : Rat := ((169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449 : Rat) / 3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801)
def q11EdgeS002G025082F00LogP6 : Rat := ((472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361 : Rat) / 17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361)
theorem q11EdgeS002G025082F00LogH6_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 6 0 = q11EdgeS002G025082F00LogH6 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082F00LogH5_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 5 1 = q11EdgeS002G025082F00LogH5 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2790958908991074835689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5070840953688192155491561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH6)) = q11EdgeS002G025082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 5 0 q11EdgeS002G025082F00LogH6 q11EdgeS002G025082F00LogH5 q11EdgeS002G025082F00LogH6_exact hBridge32
theorem q11EdgeS002G025082F00LogH4_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 4 2 = q11EdgeS002G025082F00LogH4 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH4 = N3.frac (55804369120751033383928372) (502013254415131023393664539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55779250490570113710407171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2790958908991074835689 : Int) * (1 : Int) * (55779250490570113710407171 : Int) = (2790958908991074835689 : Int) * 5070840953688192155491561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH5) = N3.frac (2790958908991074835689) (55779250490570113710407171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55779250490570113710407171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502013254415131023393664539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55779250490570113710407171 + (2790958908991074835689 : Int) * 9) * (502013254415131023393664539 : Int) = (55804369120751033383928372 : Int) * 9 * 55779250490570113710407171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH5)) = N3.frac (55804369120751033383928372) (502013254415131023393664539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502013254415131023393664539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502013254415131023393664539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55804369120751033383928372 : Int) * 502013254415131023393664539 = (55804369120751033383928372 : Int) * 502013254415131023393664539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH5)) = q11EdgeS002G025082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 4 1 q11EdgeS002G025082F00LogH5 q11EdgeS002G025082F00LogH4 q11EdgeS002G025082F00LogH5_exact hBridge32
theorem q11EdgeS002G025082F00LogH3_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 3 3 = q11EdgeS002G025082F00LogH3 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH3 = N3.frac (282968844854515927293143189380334826802048599592615) (1979933954275305808831860360265204789224814750687517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F00LogH4 = N3.frac (55804369120751033383928372) (502013254415131023393664539) := rfl
  have hInt19 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502013254415131023393664539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282847707753615115547408622895029255603544964383931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2790958908991074835689 : Int) * (55804369120751033383928372 : Int) * (282847707753615115547408622895029255603544964383931 : Int) = (17305300128687392247795212186510171214805029812 : Int) * 5070840953688192155491561 * 502013254415131023393664539 := rfl
  have hBridge23 : ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH4) = N3.frac (17305300128687392247795212186510171214805029812) (282847707753615115547408622895029255603544964383931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282847707753615115547408622895029255603544964383931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1979933954275305808831860360265204789224814750687517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282847707753615115547408622895029255603544964383931 + (17305300128687392247795212186510171214805029812 : Int) * 7) * (1979933954275305808831860360265204789224814750687517 : Int) = (282968844854515927293143189380334826802048599592615 : Int) * 7 * 282847707753615115547408622895029255603544964383931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH4)) = N3.frac (282968844854515927293143189380334826802048599592615) (1979933954275305808831860360265204789224814750687517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1979933954275305808831860360265204789224814750687517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1979933954275305808831860360265204789224814750687517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282968844854515927293143189380334826802048599592615 : Int) * 1979933954275305808831860360265204789224814750687517 = (282968844854515927293143189380334826802048599592615 : Int) * 1979933954275305808831860360265204789224814750687517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH4)) = q11EdgeS002G025082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 3 2 q11EdgeS002G025082F00LogH4 q11EdgeS002G025082F00LogH3 q11EdgeS002G025082F00LogH4_exact hBridge32
theorem q11EdgeS002G025082F00LogH2_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 2 4 = q11EdgeS002G025082F00LogH2 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH2 = N3.frac (10043878953029593270210668957459035308027295924789429376603441536809155727712) (50199650904685125738735195441858369994090547637950082418156351097459207720185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F00LogH3 = N3.frac (282968844854515927293143189380334826802048599592615) (1979933954275305808831860360265204789224814750687517) := rfl
  have hInt19 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1979933954275305808831860360265204789224814750687517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10039930180937025147747039088371673998818109527590016483631270219491841544037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2790958908991074835689 : Int) * (282968844854515927293143189380334826802048599592615 : Int) * (10039930180937025147747039088371673998818109527590016483631270219491841544037 : Int) = (789754418513624492725973817472261841837279439882578594434263463462836735 : Int) * 5070840953688192155491561 * 1979933954275305808831860360265204789224814750687517 := rfl
  have hBridge23 : ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH3) = N3.frac (789754418513624492725973817472261841837279439882578594434263463462836735) (10039930180937025147747039088371673998818109527590016483631270219491841544037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10039930180937025147747039088371673998818109527590016483631270219491841544037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50199650904685125738735195441858369994090547637950082418156351097459207720185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10039930180937025147747039088371673998818109527590016483631270219491841544037 + (789754418513624492725973817472261841837279439882578594434263463462836735 : Int) * 5) * (50199650904685125738735195441858369994090547637950082418156351097459207720185 : Int) = (10043878953029593270210668957459035308027295924789429376603441536809155727712 : Int) * 5 * 10039930180937025147747039088371673998818109527590016483631270219491841544037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH3)) = N3.frac (10043878953029593270210668957459035308027295924789429376603441536809155727712) (50199650904685125738735195441858369994090547637950082418156351097459207720185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50199650904685125738735195441858369994090547637950082418156351097459207720185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50199650904685125738735195441858369994090547637950082418156351097459207720185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10043878953029593270210668957459035308027295924789429376603441536809155727712 : Int) * 50199650904685125738735195441858369994090547637950082418156351097459207720185 = (10043878953029593270210668957459035308027295924789429376603441536809155727712 : Int) * 50199650904685125738735195441858369994090547637950082418156351097459207720185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH3)) = q11EdgeS002G025082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 2 3 q11EdgeS002G025082F00LogH3 q11EdgeS002G025082F00LogH2 q11EdgeS002G025082F00LogH3_exact hBridge32
theorem q11EdgeS002G025082F00LogH1_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 1 5 = q11EdgeS002G025082F00LogH1 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH1 = N3.frac (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489) (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F00LogH2 = N3.frac (10043878953029593270210668957459035308027295924789429376603441536809155727712) (50199650904685125738735195441858369994090547637950082418156351097459207720185) := rfl
  have hInt19 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50199650904685125738735195441858369994090547637950082418156351097459207720185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (254554445668327841126951954345978419210597817210330548352468666591279655606696284023669897754816858785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2790958908991074835689 : Int) * (10043878953029593270210668957459035308027295924789429376603441536809155727712 : Int) * (254554445668327841126951954345978419210597817210330548352468666591279655606696284023669897754816858785 : Int) = (28032053444785892608165327062487906553453791817294757754255924961956048596222080516688983623913568 : Int) * 5070840953688192155491561 * 50199650904685125738735195441858369994090547637950082418156351097459207720185 := rfl
  have hBridge23 : ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH2) = N3.frac (28032053444785892608165327062487906553453791817294757754255924961956048596222080516688983623913568) (254554445668327841126951954345978419210597817210330548352468666591279655606696284023669897754816858785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254554445668327841126951954345978419210597817210330548352468666591279655606696284023669897754816858785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 254554445668327841126951954345978419210597817210330548352468666591279655606696284023669897754816858785 + (28032053444785892608165327062487906553453791817294757754255924961956048596222080516688983623913568 : Int) * 3) * (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 : Int) = (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489 : Int) * 3 * 254554445668327841126951954345978419210597817210330548352468666591279655606696284023669897754816858785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH2)) = N3.frac (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489) (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489 : Int) * 763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 = (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489 : Int) * 763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH2)) = q11EdgeS002G025082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 1 4 q11EdgeS002G025082F00LogH2 q11EdgeS002G025082F00LogH1 q11EdgeS002G025082F00LogH2_exact hBridge32
theorem q11EdgeS002G025082F00LogH0_exact : hsum (q11EdgeS002G025082F00LogY ^ 2) 0 6 = q11EdgeS002G025082F00LogH0 := by
  have hBridge1 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt2 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge6 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge8 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F00LogH0 = N3.frac (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692) (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F00LogH1 = N3.frac (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489) (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355) := rfl
  have hInt19 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2790958908991074835689 : Int) * (254638541828662198804776450327165882930258178585782432625731434366165523752484950265219964705688599489 : Int) * (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) = (236895235629733741493328576420117469351420601327332185558315906521972165489124414464207757288111802836667168664720401454307 : Int) * 5070840953688192155491561 * 763663337004983523380855863037935257631793451630991645057405999773838966820088852071009693264450576355 := rfl
  have hBridge23 : ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH1) = N3.frac (236895235629733741493328576420117469351420601327332185558315906521972165489124414464207757288111802836667168664720401454307) (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 + (236895235629733741493328576420117469351420601327332185558315906521972165489124414464207757288111802836667168664720401454307 : Int) * 1) * (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) = (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692 : Int) * 1 * 1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH1)) = N3.frac (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692) (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692 : Int) * 1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 = (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692 : Int) * 1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F00LogY ^ 2) * q11EdgeS002G025082F00LogH1)) = q11EdgeS002G025082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 0 5 q11EdgeS002G025082F00LogH1 q11EdgeS002G025082F00LogH0 q11EdgeS002G025082F00LogH1_exact hBridge32
theorem q11EdgeS002G025082F00LogP0_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F00LogP0 := by
  have hBridge1 : q11EdgeS002G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082F00LogP1_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F00LogP1 := by
  have hBridge1 : q11EdgeS002G025082F00LogP1 = N3.frac (2790958908991074835689) (5070840953688192155491561) := rfl
  have hBridge2 : q11EdgeS002G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt4 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge8 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge10 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2790958908991074835689 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 1 * 5070840953688192155491561 := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogP0 * (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2790958908991074835689 : Int) * 5070840953688192155491561 = (2790958908991074835689 : Int) * 5070840953688192155491561 := rfl
  have hBridge19 : (q11EdgeS002G025082F00LogP0 * (q11EdgeS002G025082F00LogY ^ 2)) = q11EdgeS002G025082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 0 q11EdgeS002G025082F00LogP0 q11EdgeS002G025082F00LogP1 q11EdgeS002G025082F00LogP0_exact hBridge19
theorem q11EdgeS002G025082F00LogP2_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F00LogP2 := by
  have hBridge1 : q11EdgeS002G025082F00LogP2 = N3.frac (7789451631676650747303931065159978348104721) (25713427977601374140673511172275386873049542216721) := rfl
  have hBridge2 : q11EdgeS002G025082F00LogP1 = N3.frac (2790958908991074835689) (5070840953688192155491561) := rfl
  have hBridge3 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt4 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge8 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge10 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge9.trans hBridge8
  have hInt11 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25713427977601374140673511172275386873049542216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2790958908991074835689 : Int) * (2790958908991074835689 : Int) * (25713427977601374140673511172275386873049542216721 : Int) = (7789451631676650747303931065159978348104721 : Int) * 5070840953688192155491561 * 5070840953688192155491561 := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogP1 * (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (7789451631676650747303931065159978348104721) (25713427977601374140673511172275386873049542216721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25713427977601374140673511172275386873049542216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25713427977601374140673511172275386873049542216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7789451631676650747303931065159978348104721 : Int) * 25713427977601374140673511172275386873049542216721 = (7789451631676650747303931065159978348104721 : Int) * 25713427977601374140673511172275386873049542216721 := rfl
  have hBridge19 : (q11EdgeS002G025082F00LogP1 * (q11EdgeS002G025082F00LogY ^ 2)) = q11EdgeS002G025082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 1 q11EdgeS002G025082F00LogP1 q11EdgeS002G025082F00LogP2 q11EdgeS002G025082F00LogP1_exact hBridge19
theorem q11EdgeS002G025082F00LogP3_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F00LogP3 := by
  have hBridge1 : q11EdgeS002G025082F00LogP3 = N3.frac (21740039427583012874764112976688252555877204285651352009640187769) (130388703648532794126584923225606155828806617241428785501704808045348591481) := rfl
  have hBridge2 : q11EdgeS002G025082F00LogP2 = N3.frac (7789451631676650747303931065159978348104721) (25713427977601374140673511172275386873049542216721) := rfl
  have hBridge3 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt4 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge8 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge10 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge9.trans hBridge8
  have hInt11 : (25713427977601374140673511172275386873049542216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130388703648532794126584923225606155828806617241428785501704808045348591481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7789451631676650747303931065159978348104721 : Int) * (2790958908991074835689 : Int) * (130388703648532794126584923225606155828806617241428785501704808045348591481 : Int) = (21740039427583012874764112976688252555877204285651352009640187769 : Int) * 25713427977601374140673511172275386873049542216721 * 5070840953688192155491561 := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogP2 * (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (21740039427583012874764112976688252555877204285651352009640187769) (130388703648532794126584923225606155828806617241428785501704808045348591481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130388703648532794126584923225606155828806617241428785501704808045348591481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130388703648532794126584923225606155828806617241428785501704808045348591481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21740039427583012874764112976688252555877204285651352009640187769 : Int) * 130388703648532794126584923225606155828806617241428785501704808045348591481 = (21740039427583012874764112976688252555877204285651352009640187769 : Int) * 130388703648532794126584923225606155828806617241428785501704808045348591481 := rfl
  have hBridge19 : (q11EdgeS002G025082F00LogP2 * (q11EdgeS002G025082F00LogY ^ 2)) = q11EdgeS002G025082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 2 q11EdgeS002G025082F00LogP2 q11EdgeS002G025082F00LogP3 q11EdgeS002G025082F00LogP2_exact hBridge19
theorem q11EdgeS002G025082F00LogP4_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F00LogP4 := by
  have hBridge1 : q11EdgeS002G025082F00LogP4 = N3.frac (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841) (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841) := rfl
  have hBridge2 : q11EdgeS002G025082F00LogP3 = N3.frac (21740039427583012874764112976688252555877204285651352009640187769) (130388703648532794126584923225606155828806617241428785501704808045348591481) := rfl
  have hBridge3 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt4 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge8 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge10 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge9.trans hBridge8
  have hInt11 : (130388703648532794126584923225606155828806617241428785501704808045348591481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21740039427583012874764112976688252555877204285651352009640187769 : Int) * (2790958908991074835689 : Int) * (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 : Int) = (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841 : Int) * 130388703648532794126584923225606155828806617241428785501704808045348591481 * 5070840953688192155491561 := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogP3 * (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841) (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841 : Int) * 661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 = (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841 : Int) * 661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 := rfl
  have hBridge19 : (q11EdgeS002G025082F00LogP3 * (q11EdgeS002G025082F00LogY ^ 2)) = q11EdgeS002G025082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 3 q11EdgeS002G025082F00LogP3 q11EdgeS002G025082F00LogP4 q11EdgeS002G025082F00LogP3_exact hBridge19
theorem q11EdgeS002G025082F00LogP5_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F00LogP5 := by
  have hBridge1 : q11EdgeS002G025082F00LogP5 = N3.frac (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449) (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801) := rfl
  have hBridge2 : q11EdgeS002G025082F00LogP4 = N3.frac (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841) (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841) := rfl
  have hBridge3 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt4 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge8 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge10 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge9.trans hBridge8
  have hInt11 : (661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60675556722230036695865805610270889612784393644366952002211584241978045289172782487841 : Int) * (2790958908991074835689 : Int) * (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 : Int) = (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449 : Int) * 661180378359293093836238842457086803144409914832027398318100432704622482095315023438103630531991841 * 5070840953688192155491561 := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogP4 * (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449) (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449 : Int) * 3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 = (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449 : Int) * 3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 := rfl
  have hBridge19 : (q11EdgeS002G025082F00LogP4 * (q11EdgeS002G025082F00LogY ^ 2)) = q11EdgeS002G025082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 4 q11EdgeS002G025082F00LogP4 q11EdgeS002G025082F00LogP5 q11EdgeS002G025082F00LogP4_exact hBridge19
theorem q11EdgeS002G025082F00LogP6_exact : (q11EdgeS002G025082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F00LogP6 := by
  have hBridge1 : q11EdgeS002G025082F00LogP6 = N3.frac (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361) (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361) := rfl
  have hBridge2 : q11EdgeS002G025082F00LogP5 = N3.frac (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449) (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801) := rfl
  have hBridge3 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hInt4 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge8 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge10 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge9.trans hBridge8
  have hInt11 : (3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169342985591901219950316289972597559418678110418894678476255329596954648457474986086898556532495955715357449 : Int) * (2790958908991074835689 : Int) * (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 : Int) = (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361 : Int) * 3352740540359357518106679564311161805045006432864546928941555675737943366847503061501431443664604598850057393228143796353801 * 5070840953688192155491561 := rfl
  have hBridge15 : (q11EdgeS002G025082F00LogP5 * (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361) (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361 : Int) * 17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 = (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361 : Int) * 17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 := rfl
  have hBridge19 : (q11EdgeS002G025082F00LogP5 * (q11EdgeS002G025082F00LogY ^ 2)) = q11EdgeS002G025082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00LogY ^ 2) 5 q11EdgeS002G025082F00LogP5 q11EdgeS002G025082F00LogP6 q11EdgeS002G025082F00LogP5_exact hBridge19
def q11EdgeS002G025082F00LogPositive : QI := ⟨((146123108983 : Rat) / 68719476736), ((1168984871865 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082F00LogPositive_exact : logPos q11EdgeS002G025082F00LogArgument q11EdgeS002G025082F00LogK = q11EdgeS002G025082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082F00LogArgument q11EdgeS002G025082F00LogK q11EdgeS002G025082F00LogDown q11EdgeS002G025082F00LogUp q11EdgeS002G025082F00LogY q11EdgeS002G025082F00LogH0 q11EdgeS002G025082F00LogP6 q11EdgeS002G025082F00LogPositive
    q11EdgeS002G025082F00LogDown_exact q11EdgeS002G025082F00LogUp_exact q11EdgeS002G025082F00LogY_exact q11EdgeS002G025082F00LogH0_exact q11EdgeS002G025082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00LogDown = N3.frac (1152341154643) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082F00LogUp = N3.frac (288085288661) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G025082F00LogY = N3.frac (52829526867) (2251852782419) := rfl
  have hBridge7 : q11EdgeS002G025082F00LogH0 = N3.frac (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692) (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385) := rfl
  have hBridge8 : q11EdgeS002G025082F00LogP6 = N3.frac (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361) (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1152341154643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152341154642 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2251852782419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2251852782418 rfl
  have hInt15 : (0 : Int) * 2251852782419 ≤ (52829526867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52829526867 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G025082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52829526867 : Int) * (1291042003273982378212564960836217412411678897254177899828057251065630168401777803092515313568160882360108763561500081997667692 : Int) * (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) = (68205138198388354011865256035479750575656009567066523886963985225585873361867454899040273444758084970421792293614419188718488365851880964 : Int) * 2251852782419 * 1290805108038352644471071632259797294942327476652850567642498935159108196236288678678051105810872770557272096392835361596213385 := rfl
  have hBridge21 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0) = N3.frac (68205138198388354011865256035479750575656009567066523886963985225585873361867454899040273444758084970421792293614419188718488365851880964) (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (68205138198388354011865256035479750575656009567066523886963985225585873361867454899040273444758084970421792293614419188718488365851880964 : Int) * (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) = (136410276396776708023730512070959501151312019134133047773927970451171746723734909798080546889516169940843584587228838377436976731703761928 : Int) * 1 * 2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) = N3.frac (136410276396776708023730512070959501151312019134133047773927970451171746723734909798080546889516169940843584587228838377436976731703761928) (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38284231138549429317949622350307130643687717314646687843337515300480219862700016018714881869196837086406900290032121283244684706041542975435125064889021539340259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52829526867 : Int) * (472629314312863934096980762887910600186791178371610537048087721052947861452710638421182367586611727068805091590360596221577197361 : Int) * (38284231138549429317949622350307130643687717314646687843337515300480219862700016018714881869196837086406900290032121283244684706041542975435125064889021539340259 : Int) = (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * 2251852782419 * 17001214039144909178857636975118109986247417674397961526138865245333802343081037540474494100271082489616018213966444655258437936147576045310625773361 := rfl
  have hBridge31 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) = N3.frac (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987) (38284231138549429317949622350307130643687717314646687843337515300480219862700016018714881869196837086406900290032121283244684706041542975435125064889021539340259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2251852782419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52829526867 : Int) * (52829526867 : Int) * (5070840953688192155491561 : Int) = (2790958908991074835689 : Int) * 2251852782419 * 2251852782419 := rfl
  have hBridge36 : (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) = N3.frac (2790958908991074835689) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G025082F00LogY ^ 2) = (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogY) := pow_two q11EdgeS002G025082F00LogY
  have hBridge38 : (q11EdgeS002G025082F00LogY ^ 2) = N3.frac (2790958908991074835689) (5070840953688192155491561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5070840953688192155491561 - (2790958908991074835689 : Int) * 1) * (5070840953688192155491561 : Int) = (5068049994779201080655872 : Int) * 1 * 5070840953688192155491561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2)) = N3.frac (5068049994779201080655872) (5070840953688192155491561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38284231138549429317949622350307130643687717314646687843337515300480219862700016018714881869196837086406900290032121283244684706041542975435125064889021539340259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5070840953688192155491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38263159738963864978886363245125303682308279552241329320512052976825030805574955171915174939006715439694803088408686944745564844861117567252705473747408302112768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5068049994779201080655872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * 5070840953688192155491561 * (38263159738963864978886363245125303682308279552241329320512052976825030805574955171915174939006715439694803088408686944745564844861117567252705473747408302112768 : Int) = (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * 38284231138549429317949622350307130643687717314646687843337515300480219862700016018714881869196837086406900290032121283244684706041542975435125064889021539340259 * (5068049994779201080655872 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))) = N3.frac (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987) (38263159738963864978886363245125303682308279552241329320512052976825030805574955171915174939006715439694803088408686944745564844861117567252705473747408302112768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38263159738963864978886363245125303682308279552241329320512052976825030805574955171915174939006715439694803088408686944745564844861117567252705473747408302112768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * (19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 : Int) = (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * 1 * 38263159738963864978886363245125303682308279552241329320512052976825030805574955171915174939006715439694803088408686944745564844861117567252705473747408302112768 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2)))) = N3.frac (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987) (19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G025082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G025082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G025082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G025082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288085288661 : Int) * 1099511627776 - (1152341154643 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G025082F00LogUp - q11EdgeS002G025082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152341154643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1152341154643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1152341154643 : Int) = (1 : Int) * 1099511627776 * (1152341154643 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G025082F00LogUp - q11EdgeS002G025082F00LogDown) / q11EdgeS002G025082F00LogDown) = N3.frac (1) (1152341154643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((136410276396776708023730512070959501151312019134133047773927970451171746723734909798080546889516169940843584587228838377436976731703761928 : Int) * 19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 - (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * 2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315) * (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) = (49381007184322397962908272201110396554940290915134331704891424134029950436229606826983060924774114243264159298384575809005347267073855904270502308560814893913659 : Int) * 2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 * 19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) = N3.frac (49381007184322397962908272201110396554940290915134331704891424134029950436229606826983060924774114243264159298384575809005347267073855904270502308560814893913659) (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G025082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((49381007184322397962908272201110396554940290915134331704891424134029950436229606826983060924774114243264159298384575809005347267073855904270502308560814893913659 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120) * (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 : Int) = (213379489307925769228647066841986359864348858977154189344067562566943858601772909005912653955581839879576484286611073610947662506757278803247424447839873974104086943375129760587 : Int) * 1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogK : Rat) * L2.lo)) = N3.frac (213379489307925769228647066841986359864348858977154189344067562566943858601772909005912653955581839879576484286611073610947662506757278803247424447839873974104086943375129760587) (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((136410276396776708023730512070959501151312019134133047773927970451171746723734909798080546889516169940843584587228838377436976731703761928 : Int) * 19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 + (24968783058623232850091762596569029562062179776301588177042249130339510576166170322448576350323574184678709743759350876305951233097510997987 : Int) * 2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315) * (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) = (49381007184322397965654838337558952168450384800756924956718263909423125135704254231320407088152392978733502696920168969320005338887384500664156944201541103692229 : Int) * 2906703074096822305417309331658884499288809724436596811693584796412282458165354924659278421324493627562196551456675482267007088186700478315 * 19131579869481932489443181622562651841154139776120664660256026488412515402787477585957587469503357719847401544204343472372782422430558783626352736873704151056384 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) = N3.frac (49381007184322397965654838337558952168450384800756924956718263909423125135704254231320407088152392978733502696920168969320005338887384500664156944201541103692229) (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152341154643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((49381007184322397965654838337558952168450384800756924956718263909423125135704254231320407088152392978733502696920168969320005338887384500664156944201541103692229 : Int) * 1152341154643 + (1 : Int) * 1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120) * (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) = (49381007185235527630929609833004212398798491871095614640848784070831989470229955445713801378375507567079812850731554634741200482729895011004696665089164943600069 : Int) * 1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 * 1152341154643 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogUp - q11EdgeS002G025082F00LogDown) / q11EdgeS002G025082F00LogDown)) = N3.frac (49381007185235527630929609833004212398798491871095614640848784070831989470229955445713801378375507567079812850731554634741200482729895011004696665089164943600069) (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G025082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((49381007185235527630929609833004212398798491871095614640848784070831989470229955445713801378375507567079812850731554634741200482729895011004696665089164943600069 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120) * (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 : Int) = (213379489308012852060142165748537562133389569991299479765529411112005155894762887127605197509416881605259568343924518973945735557299133259164373095933039586228030100722252065973 : Int) * 1052236892821506286919374989240945851263477687686636556314081456862688347153311267227667310822684674591607084931238890980503033233680733099449400528053728308101120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogUp - q11EdgeS002G025082F00LogDown) / q11EdgeS002G025082F00LogDown)) + ((q11EdgeS002G025082F00LogK : Rat) * L2.hi)) = N3.frac (213379489308012852060142165748537562133389569991299479765529411112005155894762887127605197509416881605259568343924518973945735557299133259164373095933039586228030100722252065973) (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337969743728 : Int) * 100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 ≤ (213379489307925769228647066841986359864348858977154189344067562566943858601772909005912653955581839879576484286611073610947662506757278803247424447839873974104086943375129760587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28599890522559984370304617252198544383254837235140040947152937168248458024037540938113452661998802712848335177017694572906929981695821019950155872370500028617262458233539264512 rfl
  have hInt114 : (213379489307925769228647066841986359864348858977154189344067562566943858601772909005912653955581839879576484286611073610947662506757278803247424447839873974104086943375129760587 : Int) * 1099511627776 < ((2337969743728 : Int)+1) * 100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71749239423338671227322544655087703944332069931020214133459384386191882700269640155833701461563502221806576334521658891267629919892688835267720612314799683382737541766460735487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogK : Rat) * L2.lo))) = N3.frac (2337969743728) 1099511627776 := root129_rdn_cert (2337969743728 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337969743730 : Int)-1) * 100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 < (213379489308012852060142165748537562133389569991299479765529411112005155894762887127605197509416881605259568343924518973945735557299133259164373095933039586228030100722252065973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23999346385180647280907572467689153230967962734757965128864887927481355936525938923108913733124315142734212186328840461364681723030353896651400074829381915048602322552171266047 rfl
  have hInt118 : (213379489308012852060142165748537562133389569991299479765529411112005155894762887127605197509416881605259568343924518973945735557299133259164373095933039586228030100722252065973 : Int) * 1099511627776 ≤ (2337969743730 : Int) * 100349129945898655597627161907286248327586907166160255080612321554440340724307181093947154123562304934654911511539353464174559901588509855217876484685299712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76349783560718008316719589439597095096618944431402289951747433626958984787781242170838240390437989791920699325210513002809878178558155958566476409855917796951397677447828733952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogUp - q11EdgeS002G025082F00LogDown) / q11EdgeS002G025082F00LogDown)) + ((q11EdgeS002G025082F00LogK : Rat) * L2.hi))) = N3.frac (2337969743730) 1099511627776 := root129_rup_cert (2337969743730 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G025082F00LogPositive.lo = N3.frac (146123108983) (68719476736) := rfl
  have hBridge121 : q11EdgeS002G025082F00LogPositive.hi = N3.frac (1168984871865) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337969743728 : Int) * 68719476736 = (146123108983 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogK : Rat) * L2.lo))) = q11EdgeS002G025082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337969743730 : Int) * 549755813888 = (1168984871865 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082F00LogY * q11EdgeS002G025082F00LogP6) / ((1 : Rat) - (q11EdgeS002G025082F00LogY ^ 2))))) + ((q11EdgeS002G025082F00LogUp - q11EdgeS002G025082F00LogDown) / q11EdgeS002G025082F00LogDown)) + ((q11EdgeS002G025082F00LogK : Rat) * L2.hi))) = q11EdgeS002G025082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G025082F00LogValue : QI := ⟨((146123108983 : Rat) / 68719476736), ((1168984871865 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082F00LogValue_exact : logI q11EdgeS002G025082F00LogArgument = q11EdgeS002G025082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082F00LogArgument q11EdgeS002G025082F00LogK q11EdgeS002G025082F00LogPositive q11EdgeS002G025082F00LogValue q11EdgeS002G025082F00LogK_exact q11EdgeS002G025082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00LogArgument = N3.frac (212375623247784303634881254119162565432069001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (212375623247784303634881254119162565432069001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212375623247784303634881254119162565432069000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F00LogPositive.lo = N3.frac (146123108983) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G025082F00LogPositive.hi = N3.frac (1168984871865) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082F00LogValue.lo = N3.frac (146123108983) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G025082F00LogValue.hi = N3.frac (1168984871865) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146123108983 : Int) * 68719476736 = (146123108983 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G025082F00LogPositive.lo = q11EdgeS002G025082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1168984871865 : Int) * 549755813888 = (1168984871865 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082F00LogPositive.hi = q11EdgeS002G025082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082F00AtanMagnitude : Rat := ((4847833998743040303167 : Rat) / 309510892550000000000)
def q11EdgeS002G025082F00AtanReduced : Rat := ((309510892550000000000 : Rat) / 4847833998743040303167)
def q11EdgeS002G025082F00AtanRatio : Rat := ((309510892550000000000 : Rat) / 4847833998743040303167)
def q11EdgeS002G025082F00AtanDown : Rat := ((70198531007 : Rat) / 1099511627776)
def q11EdgeS002G025082F00AtanUp : Rat := ((1096852047 : Rat) / 17179869184)
def q11EdgeS002G025082F00AtanIndex : Nat := 0
theorem q11EdgeS002G025082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082F00AtanArgument = q11EdgeS002G025082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082F00AtanArgument = N3.frac (4847833998743040303167) (309510892550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (0 : Int) * 309510892550000000000 ≤ (4847833998743040303167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847833998743040303167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082F00AtanMagnitude = N3.frac (4847833998743040303167) (309510892550000000000) := rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847833998743040303167 : Int) * 309510892550000000000 = (4847833998743040303167 : Int) * 309510892550000000000 := rfl
  have hBridge11 : q11EdgeS002G025082F00AtanArgument = q11EdgeS002G025082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082F00AtanMagnitude = q11EdgeS002G025082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G025082F00AtanMagnitude = N3.frac (4847833998743040303167) (309510892550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (1 : Int) * 309510892550000000000 < (4847833998743040303167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4538323106193040303166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 309510892550000000000 * (4847833998743040303167 : Int) = (309510892550000000000 : Int) * 1 * (4847833998743040303167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082F00AtanMagnitude) = N3.frac (309510892550000000000) (4847833998743040303167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082F00AtanReduced = N3.frac (309510892550000000000) (4847833998743040303167) := rfl
  have hInt14 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (309510892550000000000 : Int) * 4847833998743040303167 = (309510892550000000000 : Int) * 4847833998743040303167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082F00AtanMagnitude) = q11EdgeS002G025082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082F00AtanIndex_exact : atIdx q11EdgeS002G025082F00AtanReduced = q11EdgeS002G025082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G025082F00AtanReduced = N3.frac (309510892550000000000) (4847833998743040303167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4847833998743040303167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4847833998743040303166 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (309510892550000000000 : Int) * 8 < (1 : Int) * 4847833998743040303167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2371746858343040303166 rfl
  have hBridge13 : q11EdgeS002G025082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082F00AtanIndex]
theorem q11EdgeS002G025082F00AtanRatio_exact : (q11EdgeS002G025082F00AtanReduced - (q11EdgeS002G025082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082F00AtanReduced * ((q11EdgeS002G025082F00AtanIndex : Rat) / 4)) = q11EdgeS002G025082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G025082F00AtanReduced = N3.frac (309510892550000000000) (4847833998743040303167) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((309510892550000000000 : Int) * 1 - (0 : Int) * 4847833998743040303167) * (4847833998743040303167 : Int) = (309510892550000000000 : Int) * 4847833998743040303167 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082F00AtanReduced - ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (309510892550000000000) (4847833998743040303167) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309510892550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4847833998743040303167 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082F00AtanReduced * ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082F00AtanReduced * ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (309510892550000000000 : Int) * 1 * (4847833998743040303167 : Int) = (309510892550000000000 : Int) * 4847833998743040303167 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F00AtanReduced - ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F00AtanReduced * ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (309510892550000000000) (4847833998743040303167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082F00AtanRatio = N3.frac (309510892550000000000) (4847833998743040303167) := rfl
  have hInt35 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4847833998743040303167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (309510892550000000000 : Int) * 4847833998743040303167 = (309510892550000000000 : Int) * 4847833998743040303167 := rfl
  have hBridge38 : ((q11EdgeS002G025082F00AtanReduced - ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F00AtanReduced * ((q11EdgeS002G025082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082F00AtanDown_exact : rdn q11EdgeS002G025082F00AtanRatio = q11EdgeS002G025082F00AtanDown := by
  have hBridge1 : q11EdgeS002G025082F00AtanRatio = N3.frac (309510892550000000000) (4847833998743040303167) := rfl
  have hInt2 : 0 < (4847833998743040303167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70198531007 : Int) * 4847833998743040303167 ≤ (309510892550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4501017721480670200831 rfl
  have hInt4 : (309510892550000000000 : Int) * 1099511627776 < ((70198531007 : Int)+1) * 4847833998743040303167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346816277262370102335 rfl
  have hBridge5 : (rdn q11EdgeS002G025082F00AtanRatio) = N3.frac (70198531007) 1099511627776 := root129_rdn_cert (70198531007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70198531007 : Int) * 1099511627776 = (70198531007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082F00AtanRatio) = q11EdgeS002G025082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082F00AtanUp_exact : rup q11EdgeS002G025082F00AtanRatio = q11EdgeS002G025082F00AtanUp := by
  have hBridge1 : q11EdgeS002G025082F00AtanRatio = N3.frac (309510892550000000000) (4847833998743040303167) := rfl
  have hInt2 : 0 < (4847833998743040303167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70198531008 : Int)-1) * 4847833998743040303167 < (309510892550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4501017721480670200830 rfl
  have hInt4 : (309510892550000000000 : Int) * 1099511627776 ≤ (70198531008 : Int) * 4847833998743040303167 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346816277262370102336 rfl
  have hBridge5 : (rup q11EdgeS002G025082F00AtanRatio) = N3.frac (70198531008) 1099511627776 := root129_rup_cert (70198531008 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F00AtanUp = N3.frac (1096852047) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70198531008 : Int) * 17179869184 = (1096852047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082F00AtanRatio) = q11EdgeS002G025082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082F00AtanH0 : Rat := ((812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G025082F00AtanH1 : Rat := ((223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G025082F00AtanH2 : Rat := ((110988297479841173096582189700298337286545675322597571468790830091854470383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G025082F00AtanH3 : Rat := ((13111952116233225232767396997917601383663595768349 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G025082F00AtanH4 : Rat := ((1204893955632823114351045 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G025082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F00AtanP1 : Rat := ((4927833755540740434049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082F00AtanP2 : Rat := ((24283545522246757952492427265005500918534401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082F00AtanP3 : Rat := ((119665275328737772223555231739290235327701962891566715185678219649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082F00AtanP4 : Rat := ((589690583131030568428591631187188333262371802375108777094151300045791252116445820428801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082F00AtanP5 : Rat := ((2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082F00AtanP6 : Rat := ((14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082F00AtanH6_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 6 0 = q11EdgeS002G025082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082F00AtanH5_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 5 1 = q11EdgeS002G025082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4927833755540740434049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH6)) = q11EdgeS002G025082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F00AtanDown ^ 2) 5 0 q11EdgeS002G025082F00AtanH6 q11EdgeS002G025082F00AtanH5 q11EdgeS002G025082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_edeedc841713e10b : q11EdgeS002G025082F00AtanH4 = N3.frac (1204893955632823114351045) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanH4_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 4 2 = q11EdgeS002G025082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH4 = N3.frac (1204893955632823114351045) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edeedc841713e10b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4927833755540740434049 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-447984886867340039459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH5) = N3.frac (-447984886867340039459) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-447984886867340039459 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204893955632823114351045 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH5)) = N3.frac (1204893955632823114351045) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204893955632823114351045 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204893955632823114351045 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH5)) = q11EdgeS002G025082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F00AtanDown ^ 2) 4 1 q11EdgeS002G025082F00AtanH5 q11EdgeS002G025082F00AtanH4 q11EdgeS002G025082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4640350595a231d : q11EdgeS002G025082F00AtanH3 = N3.frac (13111952116233225232767396997917601383663595768349) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanH3_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 3 3 = q11EdgeS002G025082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH3 = N3.frac (13111952116233225232767396997917601383663595768349) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4640350595a231d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F00AtanH4 = N3.frac (1204893955632823114351045) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edeedc841713e10b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4927833755540740434049 : Int) * (1204893955632823114351045 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-5937517106414433009395213789849399034256731205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH4) = N3.frac (-5937517106414433009395213789849399034256731205) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-5937517106414433009395213789849399034256731205 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13111952116233225232767396997917601383663595768349 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH4)) = N3.frac (13111952116233225232767396997917601383663595768349) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13111952116233225232767396997917601383663595768349 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13111952116233225232767396997917601383663595768349 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH4)) = q11EdgeS002G025082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F00AtanDown ^ 2) 3 2 q11EdgeS002G025082F00AtanH4 q11EdgeS002G025082F00AtanH3 q11EdgeS002G025082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_30173bc6a76edb26 : q11EdgeS002G025082F00AtanH2 = N3.frac (110988297479841173096582189700298337286545675322597571468790830091854470383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanH2_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 2 4 = q11EdgeS002G025082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH2 = N3.frac (110988297479841173096582189700298337286545675322597571468790830091854470383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30173bc6a76edb26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F00AtanH3 = N3.frac (13111952116233225232767396997917601383663595768349) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4640350595a231d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4927833755540740434049 : Int) * (13111952116233225232767396997917601383663595768349 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-64613520239407933433110569301105842117162036113284578574072117916115101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH3) = N3.frac (-64613520239407933433110569301105842117162036113284578574072117916115101) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-64613520239407933433110569301105842117162036113284578574072117916115101 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110988297479841173096582189700298337286545675322597571468790830091854470383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH3)) = N3.frac (110988297479841173096582189700298337286545675322597571468790830091854470383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110988297479841173096582189700298337286545675322597571468790830091854470383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110988297479841173096582189700298337286545675322597571468790830091854470383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH3)) = q11EdgeS002G025082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F00AtanDown ^ 2) 2 3 q11EdgeS002G025082F00AtanH3 q11EdgeS002G025082F00AtanH2 q11EdgeS002G025082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_537cf5d73a84b6ea : q11EdgeS002G025082F00AtanH1 = N3.frac (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanH1_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 1 5 = q11EdgeS002G025082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH1 = N3.frac (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_537cf5d73a84b6ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F00AtanH2 = N3.frac (110988297479841173096582189700298337286545675322597571468790830091854470383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30173bc6a76edb26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4927833755540740434049 : Int) * (110988297479841173096582189700298337286545675322597571468790830091854470383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-546931878791158624977744438304770674707957066333086536326737620455297461622055575019244435270767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH2) = N3.frac (-546931878791158624977744438304770674707957066333086536326737620455297461622055575019244435270767) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-546931878791158624977744438304770674707957066333086536326737620455297461622055575019244435270767 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH2)) = N3.frac (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH2)) = q11EdgeS002G025082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F00AtanDown ^ 2) 1 4 q11EdgeS002G025082F00AtanH2 q11EdgeS002G025082F00AtanH1 q11EdgeS002G025082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f16904f0e50eec1 : q11EdgeS002G025082F00AtanH0 = N3.frac (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanH0_exact : hsum (-q11EdgeS002G025082F00AtanDown ^ 2) 0 6 = q11EdgeS002G025082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge8 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (-4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F00AtanH0 = N3.frac (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f16904f0e50eec1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F00AtanH1 = N3.frac (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_537cf5d73a84b6ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4927833755540740434049 : Int) * (223731706892904400026499534709498201358576017781115454308112631200877773745345202177391774693069713 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1102512657411601252734400072061850641267488357680882134635199907011502330269106968901905466210606184431815245359835857937 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH1) = N3.frac (-1102512657411601252734400072061850641267488357680882134635199907011502330269106968901905466210606184431815245359835857937) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1102512657411601252734400072061850641267488357680882134635199907011502330269106968901905466210606184431815245359835857937 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH1)) = N3.frac (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F00AtanDown ^ 2)) * q11EdgeS002G025082F00AtanH1)) = q11EdgeS002G025082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F00AtanDown ^ 2) 0 5 q11EdgeS002G025082F00AtanH1 q11EdgeS002G025082F00AtanH0 q11EdgeS002G025082F00AtanH1_exact hBridge33
theorem q11EdgeS002G025082F00AtanP0_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1cd3d59267a51008 : q11EdgeS002G025082F00AtanP1 = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanP1_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP1 = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cd3d59267a51008
  have hBridge2 : q11EdgeS002G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge10 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4927833755540740434049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00AtanP0 * (q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4927833755540740434049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4927833755540740434049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F00AtanP0 * (q11EdgeS002G025082F00AtanDown ^ 2)) = q11EdgeS002G025082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00AtanDown ^ 2) 0 q11EdgeS002G025082F00AtanP0 q11EdgeS002G025082F00AtanP1 q11EdgeS002G025082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2be92c417e8000e : q11EdgeS002G025082F00AtanP2 = N3.frac (24283545522246757952492427265005500918534401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanP2_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP2 = N3.frac (24283545522246757952492427265005500918534401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2be92c417e8000e
  have hBridge2 : q11EdgeS002G025082F00AtanP1 = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cd3d59267a51008
  have hBridge3 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge10 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4927833755540740434049 : Int) * (4927833755540740434049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24283545522246757952492427265005500918534401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00AtanP1 * (q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (24283545522246757952492427265005500918534401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24283545522246757952492427265005500918534401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24283545522246757952492427265005500918534401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F00AtanP1 * (q11EdgeS002G025082F00AtanDown ^ 2)) = q11EdgeS002G025082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00AtanDown ^ 2) 1 q11EdgeS002G025082F00AtanP1 q11EdgeS002G025082F00AtanP2 q11EdgeS002G025082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6002d4a59444f097 : q11EdgeS002G025082F00AtanP3 = N3.frac (119665275328737772223555231739290235327701962891566715185678219649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanP3_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP3 = N3.frac (119665275328737772223555231739290235327701962891566715185678219649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6002d4a59444f097
  have hBridge2 : q11EdgeS002G025082F00AtanP2 = N3.frac (24283545522246757952492427265005500918534401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2be92c417e8000e
  have hBridge3 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge10 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24283545522246757952492427265005500918534401 : Int) * (4927833755540740434049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (119665275328737772223555231739290235327701962891566715185678219649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00AtanP2 * (q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (119665275328737772223555231739290235327701962891566715185678219649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119665275328737772223555231739290235327701962891566715185678219649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (119665275328737772223555231739290235327701962891566715185678219649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F00AtanP2 * (q11EdgeS002G025082F00AtanDown ^ 2)) = q11EdgeS002G025082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00AtanDown ^ 2) 2 q11EdgeS002G025082F00AtanP2 q11EdgeS002G025082F00AtanP3 q11EdgeS002G025082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac4f21d490e7ef1e : q11EdgeS002G025082F00AtanP4 = N3.frac (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanP4_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP4 = N3.frac (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac4f21d490e7ef1e
  have hBridge2 : q11EdgeS002G025082F00AtanP3 = N3.frac (119665275328737772223555231739290235327701962891566715185678219649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6002d4a59444f097
  have hBridge3 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge10 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119665275328737772223555231739290235327701962891566715185678219649 : Int) * (4927833755540740434049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00AtanP3 * (q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F00AtanP3 * (q11EdgeS002G025082F00AtanDown ^ 2)) = q11EdgeS002G025082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00AtanDown ^ 2) 3 q11EdgeS002G025082F00AtanP3 q11EdgeS002G025082F00AtanP4 q11EdgeS002G025082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5af61103f3169a1b : q11EdgeS002G025082F00AtanP5 = N3.frac (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanP5_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP5 = N3.frac (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5af61103f3169a1b
  have hBridge2 : q11EdgeS002G025082F00AtanP4 = N3.frac (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac4f21d490e7ef1e
  have hBridge3 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge10 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589690583131030568428591631187188333262371802375108777094151300045791252116445820428801 : Int) * (4927833755540740434049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00AtanP4 * (q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F00AtanP4 * (q11EdgeS002G025082F00AtanDown ^ 2)) = q11EdgeS002G025082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00AtanDown ^ 2) 4 q11EdgeS002G025082F00AtanP4 q11EdgeS002G025082F00AtanP5 q11EdgeS002G025082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ff1274f44b27fa2 : q11EdgeS002G025082F00AtanP6 = N3.frac (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanP6_exact : (q11EdgeS002G025082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G025082F00AtanP6 = N3.frac (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ff1274f44b27fa2
  have hBridge2 : q11EdgeS002G025082F00AtanP5 = N3.frac (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5af61103f3169a1b
  have hBridge3 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198531007 : Int) * (70198531007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927833755540740434049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F00AtanDown ^ 2) = (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanDown) := pow_two q11EdgeS002G025082F00AtanDown
  have hBridge10 : (q11EdgeS002G025082F00AtanDown ^ 2) = N3.frac (4927833755540740434049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2905897160877595564916132534287501226702434183600453996176864358682264140789175699782808244807616764040645249 : Int) * (4927833755540740434049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F00AtanP5 * (q11EdgeS002G025082F00AtanDown ^ 2)) = N3.frac (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F00AtanP5 * (q11EdgeS002G025082F00AtanDown ^ 2)) = q11EdgeS002G025082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F00AtanDown ^ 2) 5 q11EdgeS002G025082F00AtanP5 q11EdgeS002G025082F00AtanP6 q11EdgeS002G025082F00AtanP5_exact hBridge19
def q11EdgeS002G025082F00AtanSeries : QI := ⟨((896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Rat) / (4095 * 2 ^ 520)), ((896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G025082F00AtanShifted : QI := ⟨((896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Rat) / (4095 * 2 ^ 520)), ((896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G025082F00AtanPositive : QI := ⟨((404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687 : Rat) / (78105926513671875 * 2 ^ 520)), ((404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G025082F00AtanValue : QI := ⟨((1657005443855 : Rat) / 1099511627776), ((1657005443857 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3f04d885f123891a : q11EdgeS002G025082F00AtanSeries.lo = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_739071e7661a93a5 : q11EdgeS002G025082F00AtanSeries.hi = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanSeries_exact : atser q11EdgeS002G025082F00AtanRatio = q11EdgeS002G025082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082F00AtanRatio q11EdgeS002G025082F00AtanDown q11EdgeS002G025082F00AtanUp q11EdgeS002G025082F00AtanH0 q11EdgeS002G025082F00AtanP6 q11EdgeS002G025082F00AtanSeries
    q11EdgeS002G025082F00AtanDown_exact q11EdgeS002G025082F00AtanUp_exact q11EdgeS002G025082F00AtanH0_exact q11EdgeS002G025082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00AtanDown = N3.frac (70198531007) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082F00AtanUp = N3.frac (1096852047) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G025082F00AtanH0 = N3.frac (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f16904f0e50eec1
  have hBridge7 : q11EdgeS002G025082F00AtanP6 = N3.frac (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ff1274f44b27fa2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70198531007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70198531007 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (70198531007 : Int) * (812306198939964604488880139108886889772589836383524524407022497403292498605035869339436380817032810717877683926055624555503 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (57022701893465415819695143831941669680956938808061903070531297072511605447216114720171625386688337756915298524316561255566227937981521 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanH0) = N3.frac (57022701893465415819695143831941669680956938808061903070531297072511605447216114720171625386688337756915298524316561255566227937981521) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70198531007 : Int) * (14319778119502616940106719454047870282421196298894878845089957588257022772692617885183875550756756416268768389491167322022289683201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) = N3.frac (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) / (13 : Rat)) = N3.frac (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((57022701893465415819695143831941669680956938808061903070531297072511605447216114720171625386688337756915298524316561255566227937981521 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanH0) - ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) / (13 : Rat))) = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((57022701893465415819695143831941669680956938808061903070531297072511605447216114720171625386688337756915298524316561255566227937981521 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1005227388335264606687725007484029533682858195422005792440555737463575552194367849493083053746227367602189337035397162207606856271321605513407 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (896170816101578798686494255460831269236640759705886085390692208135362039011010297119243492578137651405783600109892889903868904119329976692803359244039740181253 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanH0) + ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) / (13 : Rat))) = N3.frac (896170816101578798686494255460831269236640759705886085390692208135362039011010297119243492578137651405783600109892889903868904119329976692803359244039740181253) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1096852047 : Int) * 1099511627776 - (70198531007 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082F00AtanUp - q11EdgeS002G025082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((896170816101578798686494255460831269236640759705886085390692208135362039011010297119243492578137651405783600109892889903868904119329976692803359244039740181253 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanH0) + ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F00AtanUp - q11EdgeS002G025082F00AtanDown)) = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082F00AtanSeries.lo = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f04d885f123891a
  have hBridge52 : q11EdgeS002G025082F00AtanSeries.hi = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_739071e7661a93a5
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanH0) - ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) / (13 : Rat))) = q11EdgeS002G025082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanH0) + ((q11EdgeS002G025082F00AtanDown * q11EdgeS002G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F00AtanUp - q11EdgeS002G025082F00AtanDown)) = q11EdgeS002G025082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2bb74c58df4e7570 : q11EdgeS002G025082F00AtanShifted.lo = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c5f6ae76b375024 : q11EdgeS002G025082F00AtanShifted.hi = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanShifted_exact : atanS q11EdgeS002G025082F00AtanReduced = q11EdgeS002G025082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082F00AtanReduced q11EdgeS002G025082F00AtanRatio q11EdgeS002G025082F00AtanIndex q11EdgeS002G025082F00AtanSeries q11EdgeS002G025082F00AtanShifted
    q11EdgeS002G025082F00AtanIndex_exact q11EdgeS002G025082F00AtanRatio_exact q11EdgeS002G025082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00AtanSeries.lo = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f04d885f123891a
  have hBridge5 : q11EdgeS002G025082F00AtanSeries.hi = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_739071e7661a93a5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082F00AtanSeries.lo) = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082F00AtanSeries.hi) = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082F00AtanShifted.lo = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb74c58df4e7570
  have hBridge17 : q11EdgeS002G025082F00AtanShifted.hi = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c5f6ae76b375024
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082F00AtanSeries.lo) = q11EdgeS002G025082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082F00AtanSeries.hi) = q11EdgeS002G025082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fb0c27b30f192b70 : q11EdgeS002G025082F00AtanPositive.lo = N3.frac (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f043213cbb13423 : q11EdgeS002G025082F00AtanPositive.hi = N3.frac (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F00AtanPositive_exact : atanP q11EdgeS002G025082F00AtanMagnitude = q11EdgeS002G025082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082F00AtanMagnitude q11EdgeS002G025082F00AtanReduced q11EdgeS002G025082F00AtanShifted q11EdgeS002G025082F00AtanPositive
    q11EdgeS002G025082F00AtanReduced_exact q11EdgeS002G025082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00AtanMagnitude = N3.frac (4847833998743040303167) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (1 : Int) * 309510892550000000000 < (4847833998743040303167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4538323106193040303166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082F00AtanShifted.lo = N3.frac (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb74c58df4e7570
  have hBridge24 : q11EdgeS002G025082F00AtanShifted.hi = N3.frac (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c5f6ae76b375024
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (896170816114362359000038243648338909892643775727926594784905264998130286760676194389710432792530304897828599731792381186811064240086836153210044772368998451973 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F00AtanShifted.hi) = N3.frac (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (896170816101578165393239604244129055969886044767279865190029092271712801460895695066645610126392470763459739986651300524586571819117785900483908311428266734843 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F00AtanShifted.lo) = N3.frac (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082F00AtanPositive.lo = N3.frac (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb0c27b30f192b70
  have hBridge46 : q11EdgeS002G025082F00AtanPositive.hi = N3.frac (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f043213cbb13423
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F00AtanShifted.hi) = q11EdgeS002G025082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F00AtanShifted.lo) = q11EdgeS002G025082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082F00AtanValue_exact : atanI q11EdgeS002G025082F00AtanArgument = q11EdgeS002G025082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082F00AtanArgument q11EdgeS002G025082F00AtanMagnitude q11EdgeS002G025082F00AtanPositive q11EdgeS002G025082F00AtanValue
    q11EdgeS002G025082F00AtanMagnitude_exact q11EdgeS002G025082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00AtanArgument = N3.frac (4847833998743040303167) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (0 : Int) * 309510892550000000000 ≤ (4847833998743040303167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847833998743040303167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F00AtanPositive.lo = N3.frac (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb0c27b30f192b70
  have hBridge10 : q11EdgeS002G025082F00AtanPositive.hi = N3.frac (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f043213cbb13423
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1657005443855 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117524546110732234079500058482003445215863261624916092021343548500285309073326712436401405673099281816221812959368127872555838623809232934588738887407955403646613522703450112 rfl
  have hInt13 : (404022770526823484835941895292792151216876789249086632608939837533346052856959150596220538644679221137391561677977010328445579167553442554561757097359436128322055872016468687 : Int) * 1099511627776 < ((1657005443855 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 150566144675961785074580177688176925350679721946010914237338014546788048852216133608538414888392268654435806470679041943099054687298780756478867522161938996353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G025082F00AtanPositive.lo) = N3.frac (1657005443855) 1099511627776 := root129_rdn_cert (1657005443855 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1657005443857 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117537828706732176255945993058747699763070037653239415573888695771072213899062247658803922733724689635619914261089235676643247311115472516648839076383388176898041201645584383 rfl
  have hInt17 : (404022770527067323979257725627451669857011313411212076881108416951750337800128864932357868146902642958374944171309162154709093942044549265699169603712582316260006513927599409 : Int) * 1099511627776 ≤ (1657005443857 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150552862079961842898134243111432670803472945917687590684792867276001144026480598386135897827766860835037705168957934139011645999992541174418767333186506223101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G025082F00AtanPositive.hi) = N3.frac (1657005443857) 1099511627776 := root129_rup_cert (1657005443857 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082F00AtanValue.lo = N3.frac (1657005443855) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082F00AtanValue.hi = N3.frac (1657005443857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657005443855 : Int) * 1099511627776 = (1657005443855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082F00AtanPositive.lo) = q11EdgeS002G025082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657005443857 : Int) * 1099511627776 = (1657005443857 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082F00AtanPositive.hi) = q11EdgeS002G025082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082F00 : EV := ⟨⟨((126615731809 : Rat) / 274877906944), ((506462927241 : Rat) / 1099511627776)⟩, ⟨((146123108983 : Rat) / 137438953472), ((1168984871865 : Rat) / 1099511627776)⟩, ⟨((1657005443855 : Rat) / 1099511627776), ((1657005443857 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082F00AtU_exact : edge q11EdgeS002G025082F00U q11EdgeS002G025082Y = q11EdgeS002G025082F00 := by
  refine q11Edge082_exact q11EdgeS002G025082F00U q11EdgeS002G025082Y q11EdgeS002G025082F00LogArgument q11EdgeS002G025082F00AtanArgument q11EdgeS002G025082F00LogValue q11EdgeS002G025082F00AtanValue q11EdgeS002G025082F00
    q11EdgeS002G025082F00LogArgument_exact q11EdgeS002G025082F00AtanArgument_exact q11EdgeS002G025082F00LogValue_exact q11EdgeS002G025082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F00U = N3.frac (14543501996229120909501) (5032881635875131245000) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (5032881635875131245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032881635875131244999 rfl
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (14543501996229120909501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14543501996229120909501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082F00LogValue.lo = N3.frac (146123108983) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G025082F00LogValue.hi = N3.frac (1168984871865) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (146123108983 : Int) * (137438953472 : Int) = (146123108983 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) = N3.frac (146123108983) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1168984871865 : Int) * (1099511627776 : Int) = (1168984871865 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) = N3.frac (1168984871865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082F00AtanValue.lo = N3.frac (1657005443855) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082F00AtanValue.hi = N3.frac (1657005443857) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((146123108983 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8684155511 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) - (1 : Rat)) = N3.frac (8684155511) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14543501996229120909501 : Int) * (8684155511 : Int) * (691713984983125409183448432640000 : Int) = (126298033009792621564928441410011 : Int) * 5032881635875131245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) - (1 : Rat))) = N3.frac (126298033009792621564928441410011) (691713984983125409183448432640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1657005443855 : Int) * (37757313590781954649751552 : Int) = (10497978313750749783984375 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.lo) = N3.frac (10497978313750749783984375) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((126298033009792621564928441410011 : Int) * 37757313590781954649751552 + (10497978313750749783984375 : Int) * 691713984983125409183448432640000) * (691713984983125409183448432640000 : Int) = (318620995717706357607522191410011 : Int) * 691713984983125409183448432640000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.lo)) = N3.frac (318620995717706357607522191410011) (691713984983125409183448432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1168984871865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (69473244089 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) - (1 : Rat)) = N3.frac (69473244089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14543501996229120909501 : Int) * (69473244089 : Int) * (5533711879865003273467587461120000 : Int) = (1010384264092884474515656652189589 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) - (1 : Rat))) = N3.frac (1010384264092884474515656652189589) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1657005443857 : Int) * (37757313590781954649751552 : Int) = (10497978313763420808515625 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.hi) = N3.frac (10497978313763420808515625) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1010384264092884474515656652189589 : Int) * 37757313590781954649751552 + (10497978313763420808515625 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (2548967965758051428211706652189589 : Int) * 5533711879865003273467587461120000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.hi)) = N3.frac (2548967965758051428211706652189589) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691713984983125409183448432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (506462927236 : Int) * 691713984983125409183448432640000 ≤ (318620995717706357607522191410011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553001839091115903553271849025536 rfl
  have hInt80 : (318620995717706357607522191410011 : Int) * 1099511627776 < ((506462927236 : Int)+1) * 691713984983125409183448432640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138712145892009505630176583614463 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.lo))) = N3.frac (506462927236) 1099511627776 := root129_rdn_cert (506462927236 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((506462927241 : Int)-1) * 5533711879865003273467587461120000 < (2548967965758051428211706652189589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321781698398619068427587041624063 rfl
  have hInt84 : (2548967965758051428211706652189589 : Int) * 1099511627776 ≤ (506462927241 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5211930181466384205040000419495936 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.hi))) = N3.frac (506462927241) 1099511627776 := root129_rup_cert (506462927241 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082F00.g.lo = N3.frac (126615731809) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (506462927236 : Int) * 274877906944 = (126615731809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.lo))) = q11EdgeS002G025082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082F00.g.hi = N3.frac (506462927241) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (506462927241 : Int) * 1099511627776 = (506462927241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F00AtanValue.hi))) = q11EdgeS002G025082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082F00.l.lo = N3.frac (146123108983) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (146123108983 : Int) * 137438953472 = (146123108983 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.lo) = q11EdgeS002G025082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082F00.l.hi = N3.frac (1168984871865) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1168984871865 : Int) * 1099511627776 = (1168984871865 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F00LogValue.hi) = q11EdgeS002G025082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082F00.a.lo = N3.frac (1657005443855) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657005443855 : Int) * 1099511627776 = (1657005443855 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082F00AtanValue.lo = q11EdgeS002G025082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082F00.a.hi = N3.frac (1657005443857) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657005443857 : Int) * 1099511627776 = (1657005443857 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082F00AtanValue.hi = q11EdgeS002G025082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082F00_exact : edge (q11EdgeS002G025082X + frequencyEdge 0) q11EdgeS002G025082Y = q11EdgeS002G025082F00 := by
  rw [q11EdgeS002G025082F00U_exact]
  exact q11EdgeS002G025082F00AtU_exact

end Li2Lean.P0.Q11Data
end
