/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082F00U : Rat := ((14532074339537414782629 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082F00LogArgument : Rat := ((211186756993606182026275622363050175320151641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082F00AtanArgument : Rat := ((14532074339537414782629 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082F00U_exact : q11EdgeS000G008082X + frequencyEdge 0 = q11EdgeS000G008082F00U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 2 + (1 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (14532074339537414782629 : Int) * 5000212520118395605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G008082X + frequencyEdge 0) = N3.frac (14532074339537414782629) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082F00U = N3.frac (14532074339537414782629) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532074339537414782629 : Int) * 5000212520118395605000 = (14532074339537414782629 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X + frequencyEdge 0) = q11EdgeS000G008082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082F00LogArgument_exact : q11EdgeS000G008082F00U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082F00LogArgument := by
  have hBridge1 : q11EdgeS000G008082F00U = N3.frac (14532074339537414782629) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532074339537414782629 : Int) * (14532074339537414782629 : Int) * (25002125246348756772881966719283316025000000 : Int) = (211181184609841790065373122363050175320151641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082F00U * q11EdgeS000G008082F00U) = N3.frac (211181184609841790065373122363050175320151641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00U ^ 2) = (q11EdgeS000G008082F00U * q11EdgeS000G008082F00U) := pow_two q11EdgeS000G008082F00U
  have hBridge8 : (q11EdgeS000G008082F00U ^ 2) = N3.frac (211181184609841790065373122363050175320151641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211181184609841790065373122363050175320151641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (211186756993606182026275622363050175320151641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082F00U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (211186756993606182026275622363050175320151641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082F00LogArgument = N3.frac (211186756993606182026275622363050175320151641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211186756993606182026275622363050175320151641 : Int) * 25002125246348756772881966719283316025000000 = (211186756993606182026275622363050175320151641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082F00U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082F00AtanArgument_exact : q11EdgeS000G008082F00U / q11EdgeS000G008082Y = q11EdgeS000G008082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G008082F00U = N3.frac (14532074339537414782629) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532074339537414782629 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (14532074339537414782629 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082F00U / q11EdgeS000G008082Y) = N3.frac (14532074339537414782629) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082F00AtanArgument = N3.frac (14532074339537414782629) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532074339537414782629 : Int) * 74648400950000000000 = (14532074339537414782629 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082F00U / q11EdgeS000G008082Y) = q11EdgeS000G008082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082F00LogK : Int := 3
def q11EdgeS000G008082F00LogDown : Rat := ((1160912785707 : Rat) / 1099511627776)
def q11EdgeS000G008082F00LogUp : Rat := ((290228196427 : Rat) / 274877906944)
def q11EdgeS000G008082F00LogY : Rat := ((61401157931 : Rat) / 2260424413483)
theorem q11EdgeS000G008082F00LogK_exact : logRed q11EdgeS000G008082F00LogArgument = q11EdgeS000G008082F00LogK := by
  have hBridge1 : q11EdgeS000G008082F00LogArgument = N3.frac (211186756993606182026275622363050175320151641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7378186862725369442546889878414238630353961 : Int) * 211186756993606182026275622363050175320151641 + (-62321716281273005577650030953865081882735681 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082F00LogArgument.num = (211186756993606182026275622363050175320151641 : Int) ∧ q11EdgeS000G008082F00LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (7378186862725369442546889878414238630353961) (-62321716281273005577650030953865081882735681) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211186756993606182026275622363050175320151641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211186756993606182026275622363050175320151641 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211186756993606182026275622363050175320151641 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200017001970790054183055733754266528200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211186756993606182026275622363050175320151641 : Int) * 1 * (200017001970790054183055733754266528200000000 : Int) = (211186756993606182026275622363050175320151641 : Int) * 25002125246348756772881966719283316025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082F00LogArgument / pow2z (3 : Int)) = N3.frac (211186756993606182026275622363050175320151641) (200017001970790054183055733754266528200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200017001970790054183055733754266528200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200017001970790054183055733754266528199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211186756993606182026275622363050175320151641 : Int) * 3 ≤ (4 : Int) * 200017001970790054183055733754266528200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166507736902341670653396067927915586839545077 rfl
  have hBridge42 : (q11EdgeS000G008082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200017001970790054183055733754266528200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200017001970790054183055733754266528199999999 rfl
  have hInt45 : (2 : Int) * 200017001970790054183055733754266528200000000 ≤ (211186756993606182026275622363050175320151641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233526267039238437712715399580617469560454923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G008082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211186756993606182026275622363050175320151641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G008082F00LogDown_exact : rdn (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK) = q11EdgeS000G008082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogArgument = N3.frac (211186756993606182026275622363050175320151641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200017001970790054183055733754266528200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211186756993606182026275622363050175320151641 : Int) * 1 * (200017001970790054183055733754266528200000000 : Int) = (211186756993606182026275622363050175320151641 : Int) * 25002125246348756772881966719283316025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK) = N3.frac (211186756993606182026275622363050175320151641) (200017001970790054183055733754266528200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200017001970790054183055733754266528200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160912785707 : Int) * 200017001970790054183055733754266528200000000 ≤ (211186756993606182026275622363050175320151641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102094378706163556920301253412640293667580416 rfl
  have hInt18 : (211186756993606182026275622363050175320151641 : Int) * 1099511627776 < ((1160912785707 : Int)+1) * 200017001970790054183055733754266528200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97922623264626497262754480341626234532419583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK)) = N3.frac (1160912785707) 1099511627776 := root129_rdn_cert (1160912785707 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F00LogDown = N3.frac (1160912785707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160912785707 : Int) * 1099511627776 = (1160912785707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK)) = q11EdgeS000G008082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F00LogUp_exact : rup (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK) = q11EdgeS000G008082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G008082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogArgument = N3.frac (211186756993606182026275622363050175320151641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200017001970790054183055733754266528200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211186756993606182026275622363050175320151641 : Int) * 1 * (200017001970790054183055733754266528200000000 : Int) = (211186756993606182026275622363050175320151641 : Int) * 25002125246348756772881966719283316025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK) = N3.frac (211186756993606182026275622363050175320151641) (200017001970790054183055733754266528200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200017001970790054183055733754266528200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160912785708 : Int)-1) * 200017001970790054183055733754266528200000000 < (211186756993606182026275622363050175320151641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102094378706163556920301253412640293667580415 rfl
  have hInt18 : (211186756993606182026275622363050175320151641 : Int) * 1099511627776 ≤ (1160912785708 : Int) * 200017001970790054183055733754266528200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97922623264626497262754480341626234532419584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK)) = N3.frac (1160912785708) 1099511627776 := root129_rup_cert (1160912785708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082F00LogUp = N3.frac (290228196427) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160912785708 : Int) * 274877906944 = (290228196427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082F00LogArgument / pow2z q11EdgeS000G008082F00LogK)) = q11EdgeS000G008082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082F00LogY_exact : logCoordinate q11EdgeS000G008082F00LogDown = q11EdgeS000G008082F00LogY := by
  have hBridge1 : q11EdgeS000G008082F00LogDown = N3.frac (1160912785707) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160912785707 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61401157931 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082F00LogDown - (1 : Rat)) = N3.frac (61401157931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160912785707 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260424413483 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082F00LogDown + (1 : Rat)) = N3.frac (2260424413483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61401157931 : Int) * 1099511627776 * (2260424413483 : Int) = (61401157931 : Int) * 1099511627776 * (2260424413483 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082F00LogDown - (1 : Rat)) / (q11EdgeS000G008082F00LogDown + (1 : Rat))) = N3.frac (61401157931) (2260424413483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082F00LogDown = ((q11EdgeS000G008082F00LogDown - (1 : Rat)) / (q11EdgeS000G008082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082F00LogDown = N3.frac (61401157931) (2260424413483) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt23 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61401157931 : Int) * 2260424413483 = (61401157931 : Int) * 2260424413483 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082F00LogDown = q11EdgeS000G008082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082F00LogH0 : Rat := ((12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972 : Rat) / 12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785)
def q11EdgeS000G008082F00LogH1 : Rat := ((787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267 : Rat) / 2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065)
def q11EdgeS000G008082F00LogH2 : Rat := ((92491565917745796321608732694225300883817878541017812877933015707530164880992 : Rat) / 462214083531761959849558743024882291603775380736465440437567739041642383521585)
def q11EdgeS000G008082F00LogH3 : Rat := ((2586094958094052531391395647363338732274199873916735 : Rat) / 18092275462044140875467678337005305094471271704694053)
def q11EdgeS000G008082F00LogH4 : Rat := ((56238634739527018511911028 : Rat) / 505842334377926490666937611)
def q11EdgeS000G008082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F00LogP1 : Rat := ((3770102195267604200761 : Rat) / 5109518529069964552191289)
def q11EdgeS000G008082F00LogP2 : Rat := ((14213670562761608394432145549054933592979121 : Rat) / 26107179598909294192594052434351089602411647481521)
def q11EdgeS000G008082F00LogP3 : Rat := ((53586990591478063020407031016418368066571089694303702756165311081 : Rat) / 133395117902384403996986650223631252988102562983106909217191266678684670569)
def q11EdgeS000G008082F00LogP4 : Rat := ((202028430866715897476004591140672383654151146235290950057079375279802453732023941932641 : Rat) / 681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441)
def q11EdgeS000G008082F00LogP5 : Rat := ((761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801 : Rat) / 3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449)
def q11EdgeS000G008082F00LogP6 : Rat := ((2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561 : Rat) / 17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761)
theorem q11EdgeS000G008082F00LogH6_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 6 0 = q11EdgeS000G008082F00LogH6 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082F00LogH5_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 5 1 = q11EdgeS000G008082F00LogH5 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3770102195267604200761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109518529069964552191289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH6)) = q11EdgeS000G008082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 5 0 q11EdgeS000G008082F00LogH6 q11EdgeS000G008082F00LogH5 q11EdgeS000G008082F00LogH6_exact hBridge32
theorem q11EdgeS000G008082F00LogH4_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 4 2 = q11EdgeS000G008082F00LogH4 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH4 = N3.frac (56238634739527018511911028) (505842334377926490666937611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56204703819769610074104179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3770102195267604200761 : Int) * (1 : Int) * (56204703819769610074104179 : Int) = (3770102195267604200761 : Int) * 5109518529069964552191289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH5) = N3.frac (3770102195267604200761) (56204703819769610074104179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56204703819769610074104179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505842334377926490666937611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56204703819769610074104179 + (3770102195267604200761 : Int) * 9) * (505842334377926490666937611 : Int) = (56238634739527018511911028 : Int) * 9 * 56204703819769610074104179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH5)) = N3.frac (56238634739527018511911028) (505842334377926490666937611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505842334377926490666937611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505842334377926490666937611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56238634739527018511911028 : Int) * 505842334377926490666937611 = (56238634739527018511911028 : Int) * 505842334377926490666937611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH5)) = q11EdgeS000G008082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 4 1 q11EdgeS000G008082F00LogH5 q11EdgeS000G008082F00LogH4 q11EdgeS000G008082F00LogH5_exact hBridge32
theorem q11EdgeS000G008082F00LogH3_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 3 3 = q11EdgeS000G008082F00LogH3 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH3 = N3.frac (2586094958094052531391395647363338732274199873916735) (18092275462044140875467678337005305094471271704694053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F00LogH4 = N3.frac (56238634739527018511911028) (505842334377926490666937611) := rfl
  have hInt19 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505842334377926490666937611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2584610780292020125066811191000757870638753100670579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3770102195267604200761 : Int) * (56238634739527018511911028 : Int) * (2584610780292020125066811191000757870638753100670579 : Int) = (212025400290343760654922337511551662206681892308 : Int) * 5109518529069964552191289 * 505842334377926490666937611 := rfl
  have hBridge23 : ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH4) = N3.frac (212025400290343760654922337511551662206681892308) (2584610780292020125066811191000757870638753100670579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2584610780292020125066811191000757870638753100670579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18092275462044140875467678337005305094471271704694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2584610780292020125066811191000757870638753100670579 + (212025400290343760654922337511551662206681892308 : Int) * 7) * (18092275462044140875467678337005305094471271704694053 : Int) = (2586094958094052531391395647363338732274199873916735 : Int) * 7 * 2584610780292020125066811191000757870638753100670579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH4)) = N3.frac (2586094958094052531391395647363338732274199873916735) (18092275462044140875467678337005305094471271704694053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18092275462044140875467678337005305094471271704694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18092275462044140875467678337005305094471271704694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2586094958094052531391395647363338732274199873916735 : Int) * 18092275462044140875467678337005305094471271704694053 = (2586094958094052531391395647363338732274199873916735 : Int) * 18092275462044140875467678337005305094471271704694053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH4)) = q11EdgeS000G008082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 3 2 q11EdgeS000G008082F00LogH4 q11EdgeS000G008082F00LogH3 q11EdgeS000G008082F00LogH4_exact hBridge32
theorem q11EdgeS000G008082F00LogH2_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 2 4 = q11EdgeS000G008082F00LogH2 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH2 = N3.frac (92491565917745796321608732694225300883817878541017812877933015707530164880992) (462214083531761959849558743024882291603775380736465440437567739041642383521585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F00LogH3 = N3.frac (2586094958094052531391395647363338732274199873916735) (18092275462044140875467678337005305094471271704694053) := rfl
  have hInt19 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18092275462044140875467678337005305094471271704694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92442816706352391969911748604976458320755076147293088087513547808328476704317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3770102195267604200761 : Int) * (2586094958094052531391395647363338732274199873916735 : Int) * (92442816706352391969911748604976458320755076147293088087513547808328476704317 : Int) = (9749842278680870339396817849768512612560478744944958083893579840337635335 : Int) * 5109518529069964552191289 * 18092275462044140875467678337005305094471271704694053 := rfl
  have hBridge23 : ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH3) = N3.frac (9749842278680870339396817849768512612560478744944958083893579840337635335) (92442816706352391969911748604976458320755076147293088087513547808328476704317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92442816706352391969911748604976458320755076147293088087513547808328476704317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462214083531761959849558743024882291603775380736465440437567739041642383521585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92442816706352391969911748604976458320755076147293088087513547808328476704317 + (9749842278680870339396817849768512612560478744944958083893579840337635335 : Int) * 5) * (462214083531761959849558743024882291603775380736465440437567739041642383521585 : Int) = (92491565917745796321608732694225300883817878541017812877933015707530164880992 : Int) * 5 * 92442816706352391969911748604976458320755076147293088087513547808328476704317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH3)) = N3.frac (92491565917745796321608732694225300883817878541017812877933015707530164880992) (462214083531761959849558743024882291603775380736465440437567739041642383521585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462214083531761959849558743024882291603775380736465440437567739041642383521585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462214083531761959849558743024882291603775380736465440437567739041642383521585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92491565917745796321608732694225300883817878541017812877933015707530164880992 : Int) * 462214083531761959849558743024882291603775380736465440437567739041642383521585 = (92491565917745796321608732694225300883817878541017812877933015707530164880992 : Int) * 462214083531761959849558743024882291603775380736465440437567739041642383521585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH3)) = q11EdgeS000G008082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 2 3 q11EdgeS000G008082F00LogH3 q11EdgeS000G008082F00LogH2 q11EdgeS000G008082F00LogH3_exact hBridge32
theorem q11EdgeS000G008082F00LogH1_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 1 5 = q11EdgeS000G008082F00LogH1 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH1 = N3.frac (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267) (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F00LogH2 = N3.frac (92491565917745796321608732694225300883817878541017812877933015707530164880992) (462214083531761959849558743024882291603775380736465440437567739041642383521585) := rfl
  have hInt19 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462214083531761959849558743024882291603775380736465440437567739041642383521585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3770102195267604200761 : Int) * (92491565917745796321608732694225300883817878541017812877933015707530164880992 : Int) * (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) = (348702655710231747738671720353078669313013475710813484170446174152592470568647921679716414840834912 : Int) * 5109518529069964552191289 * 462214083531761959849558743024882291603775380736465440437567739041642383521585 := rfl
  have hBridge23 : ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH2) = N3.frac (348702655710231747738671720353078669313013475710813484170446174152592470568647921679716414840834912) (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 + (348702655710231747738671720353078669313013475710813484170446174152592470568647921679716414840834912 : Int) * 3) * (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) = (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267 : Int) * 3 * 2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH2)) = N3.frac (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267) (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267 : Int) * 2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 = (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267 : Int) * 2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH2)) = q11EdgeS000G008082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 1 4 q11EdgeS000G008082F00LogH2 q11EdgeS000G008082F00LogH1 q11EdgeS000G008082F00LogH2_exact hBridge32
theorem q11EdgeS000G008082F00LogH0_exact : hsum (q11EdgeS000G008082F00LogY ^ 2) 0 6 = q11EdgeS000G008082F00LogH0 := by
  have hBridge1 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt2 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge6 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge8 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082F00LogH0 = N3.frac (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972) (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082F00LogH1 = N3.frac (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267) (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065) := rfl
  have hInt19 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3770102195267604200761 : Int) * (787579177389920263494232412745622797130830577144470163012286797419253695691510695551446918666967659267 : Int) * (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) = (2969253985624792252576019443302311074050957119292860954233476558523563086034718218833108992388049397023518843054580510102187 : Int) * 5109518529069964552191289 * 2361691424202630095239481223075809155384552691006278048584349053735303309662826142889301606756380473065 := rfl
  have hBridge23 : ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH1) = N3.frac (2969253985624792252576019443302311074050957119292860954233476558523563086034718218833108992388049397023518843054580510102187) (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 + (2969253985624792252576019443302311074050957119292860954233476558523563086034718218833108992388049397023518843054580510102187 : Int) * 1) * (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) = (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972 : Int) * 1 * 12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH1)) = N3.frac (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972) (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972 : Int) * 12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 = (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972 : Int) * 12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082F00LogY ^ 2) * q11EdgeS000G008082F00LogH1)) = q11EdgeS000G008082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 0 5 q11EdgeS000G008082F00LogH1 q11EdgeS000G008082F00LogH0 q11EdgeS000G008082F00LogH1_exact hBridge32
theorem q11EdgeS000G008082F00LogP0_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F00LogP0 := by
  have hBridge1 : q11EdgeS000G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082F00LogP1_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F00LogP1 := by
  have hBridge1 : q11EdgeS000G008082F00LogP1 = N3.frac (3770102195267604200761) (5109518529069964552191289) := rfl
  have hBridge2 : q11EdgeS000G008082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt4 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge8 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge10 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3770102195267604200761 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 1 * 5109518529069964552191289 := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogP0 * (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3770102195267604200761 : Int) * 5109518529069964552191289 = (3770102195267604200761 : Int) * 5109518529069964552191289 := rfl
  have hBridge19 : (q11EdgeS000G008082F00LogP0 * (q11EdgeS000G008082F00LogY ^ 2)) = q11EdgeS000G008082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 0 q11EdgeS000G008082F00LogP0 q11EdgeS000G008082F00LogP1 q11EdgeS000G008082F00LogP0_exact hBridge19
theorem q11EdgeS000G008082F00LogP2_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F00LogP2 := by
  have hBridge1 : q11EdgeS000G008082F00LogP2 = N3.frac (14213670562761608394432145549054933592979121) (26107179598909294192594052434351089602411647481521) := rfl
  have hBridge2 : q11EdgeS000G008082F00LogP1 = N3.frac (3770102195267604200761) (5109518529069964552191289) := rfl
  have hBridge3 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt4 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge8 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge10 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge9.trans hBridge8
  have hInt11 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26107179598909294192594052434351089602411647481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3770102195267604200761 : Int) * (3770102195267604200761 : Int) * (26107179598909294192594052434351089602411647481521 : Int) = (14213670562761608394432145549054933592979121 : Int) * 5109518529069964552191289 * 5109518529069964552191289 := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogP1 * (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (14213670562761608394432145549054933592979121) (26107179598909294192594052434351089602411647481521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26107179598909294192594052434351089602411647481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26107179598909294192594052434351089602411647481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14213670562761608394432145549054933592979121 : Int) * 26107179598909294192594052434351089602411647481521 = (14213670562761608394432145549054933592979121 : Int) * 26107179598909294192594052434351089602411647481521 := rfl
  have hBridge19 : (q11EdgeS000G008082F00LogP1 * (q11EdgeS000G008082F00LogY ^ 2)) = q11EdgeS000G008082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 1 q11EdgeS000G008082F00LogP1 q11EdgeS000G008082F00LogP2 q11EdgeS000G008082F00LogP1_exact hBridge19
theorem q11EdgeS000G008082F00LogP3_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F00LogP3 := by
  have hBridge1 : q11EdgeS000G008082F00LogP3 = N3.frac (53586990591478063020407031016418368066571089694303702756165311081) (133395117902384403996986650223631252988102562983106909217191266678684670569) := rfl
  have hBridge2 : q11EdgeS000G008082F00LogP2 = N3.frac (14213670562761608394432145549054933592979121) (26107179598909294192594052434351089602411647481521) := rfl
  have hBridge3 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt4 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge8 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge10 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge9.trans hBridge8
  have hInt11 : (26107179598909294192594052434351089602411647481521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133395117902384403996986650223631252988102562983106909217191266678684670569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14213670562761608394432145549054933592979121 : Int) * (3770102195267604200761 : Int) * (133395117902384403996986650223631252988102562983106909217191266678684670569 : Int) = (53586990591478063020407031016418368066571089694303702756165311081 : Int) * 26107179598909294192594052434351089602411647481521 * 5109518529069964552191289 := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogP2 * (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (53586990591478063020407031016418368066571089694303702756165311081) (133395117902384403996986650223631252988102562983106909217191266678684670569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133395117902384403996986650223631252988102562983106909217191266678684670569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133395117902384403996986650223631252988102562983106909217191266678684670569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53586990591478063020407031016418368066571089694303702756165311081 : Int) * 133395117902384403996986650223631252988102562983106909217191266678684670569 = (53586990591478063020407031016418368066571089694303702756165311081 : Int) * 133395117902384403996986650223631252988102562983106909217191266678684670569 := rfl
  have hBridge19 : (q11EdgeS000G008082F00LogP2 * (q11EdgeS000G008082F00LogY ^ 2)) = q11EdgeS000G008082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 2 q11EdgeS000G008082F00LogP2 q11EdgeS000G008082F00LogP3 q11EdgeS000G008082F00LogP2_exact hBridge19
theorem q11EdgeS000G008082F00LogP4_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F00LogP4 := by
  have hBridge1 : q11EdgeS000G008082F00LogP4 = N3.frac (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641) (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441) := rfl
  have hBridge2 : q11EdgeS000G008082F00LogP3 = N3.frac (53586990591478063020407031016418368066571089694303702756165311081) (133395117902384403996986650223631252988102562983106909217191266678684670569) := rfl
  have hBridge3 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt4 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge8 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge10 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge9.trans hBridge8
  have hInt11 : (133395117902384403996986650223631252988102562983106909217191266678684670569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53586990591478063020407031016418368066571089694303702756165311081 : Int) * (3770102195267604200761 : Int) * (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 : Int) = (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641 : Int) * 133395117902384403996986650223631252988102562983106909217191266678684670569 * 5109518529069964552191289 := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogP3 * (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641) (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641 : Int) * 681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 = (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641 : Int) * 681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 := rfl
  have hBridge19 : (q11EdgeS000G008082F00LogP3 * (q11EdgeS000G008082F00LogY ^ 2)) = q11EdgeS000G008082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 3 q11EdgeS000G008082F00LogP3 q11EdgeS000G008082F00LogP4 q11EdgeS000G008082F00LogP3_exact hBridge19
theorem q11EdgeS000G008082F00LogP5_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F00LogP5 := by
  have hBridge1 : q11EdgeS000G008082F00LogP5 = N3.frac (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801) (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449) := rfl
  have hBridge2 : q11EdgeS000G008082F00LogP4 = N3.frac (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641) (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441) := rfl
  have hBridge3 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt4 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge8 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge10 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge9.trans hBridge8
  have hInt11 : (681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202028430866715897476004591140672383654151146235290950057079375279802453732023941932641 : Int) * (3770102195267604200761 : Int) * (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 : Int) = (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801 : Int) * 681584826609705655191769472749151271395253301877713722535165672073680608849300474138326582036473441 * 5109518529069964552191289 := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogP4 * (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801) (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801 : Int) * 3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 = (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801 : Int) * 3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 := rfl
  have hBridge19 : (q11EdgeS000G008082F00LogP4 * (q11EdgeS000G008082F00LogY ^ 2)) = q11EdgeS000G008082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 4 q11EdgeS000G008082F00LogP4 q11EdgeS000G008082F00LogP5 q11EdgeS000G008082F00LogP4_exact hBridge19
theorem q11EdgeS000G008082F00LogP6_exact : (q11EdgeS000G008082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F00LogP6 := by
  have hBridge1 : q11EdgeS000G008082F00LogP6 = N3.frac (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561) (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761) := rfl
  have hBridge2 : q11EdgeS000G008082F00LogP5 = N3.frac (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801) (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449) := rfl
  have hBridge3 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hInt4 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge8 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge10 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge9.trans hBridge8
  have hInt11 : (3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (761667830717075014288766319150445533178163571831350275402017396773933063533178121649727324898796068502939801 : Int) * (3770102195267604200761 : Int) * (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 : Int) = (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561 : Int) * 3482570300695230073612556584223051600542103396348720467197315463789520074905945422332795813141249044345207754510638400055449 * 5109518529069964552191289 := rfl
  have hBridge15 : (q11EdgeS000G008082F00LogP5 * (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561) (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561 : Int) * 17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 = (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561 : Int) * 17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 := rfl
  have hBridge19 : (q11EdgeS000G008082F00LogP5 * (q11EdgeS000G008082F00LogY ^ 2)) = q11EdgeS000G008082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00LogY ^ 2) 5 q11EdgeS000G008082F00LogP5 q11EdgeS000G008082F00LogP6 q11EdgeS000G008082F00LogP5_exact hBridge19
def q11EdgeS000G008082F00LogPositive : QI := ⟨((586529534193 : Rat) / 274877906944), ((1173059068387 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F00LogPositive_exact : logPos q11EdgeS000G008082F00LogArgument q11EdgeS000G008082F00LogK = q11EdgeS000G008082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082F00LogArgument q11EdgeS000G008082F00LogK q11EdgeS000G008082F00LogDown q11EdgeS000G008082F00LogUp q11EdgeS000G008082F00LogY q11EdgeS000G008082F00LogH0 q11EdgeS000G008082F00LogP6 q11EdgeS000G008082F00LogPositive
    q11EdgeS000G008082F00LogDown_exact q11EdgeS000G008082F00LogUp_exact q11EdgeS000G008082F00LogY_exact q11EdgeS000G008082F00LogH0_exact q11EdgeS000G008082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00LogDown = N3.frac (1160912785707) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082F00LogUp = N3.frac (290228196427) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G008082F00LogY = N3.frac (61401157931) (2260424413483) := rfl
  have hBridge7 : q11EdgeS000G008082F00LogH0 = N3.frac (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972) (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785) := rfl
  have hBridge8 : q11EdgeS000G008082F00LogP6 = N3.frac (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561) (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160912785707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160912785706 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260424413483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260424413482 rfl
  have hInt15 : (0 : Int) * 2260424413483 ≤ (61401157931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61401157931 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G008082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61401157931 : Int) * (12070075345894596997320084583776176106952439225467609279792931558589210622635135606601970601526815988053168388222416636702232972 : Int) * (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) = (741116602552343602712048897286719389498255467988615994713566957606410100993042804770569083160167098214028401430181324264635657734127500932 : Int) * 2260424413483 * 12067106091908972205067508564332873795878388268348316418838698082030687059549100888383137492534427938656144869379362056192130785 := rfl
  have hBridge21 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0) = N3.frac (741116602552343602712048897286719389498255467988615994713566957606410100993042804770569083160167098214028401430181324264635657734127500932) (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (741116602552343602712048897286719389498255467988615994713566957606410100993042804770569083160167098214028401430181324264635657734127500932 : Int) * (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) = (1482233205104687205424097794573438778996510935977231989427133915212820201986085609541138166320334196428056802860362648529271315468255001864 : Int) * 1 * 27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) = N3.frac (1482233205104687205424097794573438778996510935977231989427133915212820201986085609541138166320334196428056802860362648529271315468255001864) (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40222574028026308300148306766780361683602888447495891717299765160770215433090440999507755974854461169297923934057111505888043533679202160260585156455842817849563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61401157931 : Int) * (2871565560651158446434141768385593205559890633653618813964653798537985065040215469022922374802755722293428604825821406225501388561 : Int) * (40222574028026308300148306766780361683602888447495891717299765160770215433090440999507755974854461169297923934057111505888043533679202160260585156455842817849563 : Int) = (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * 2260424413483 * 17794257480191036114604216285035550630434072158021872711465535141135622640225809339760785030837481934151903074434607215037244533960982773352054783761 := rfl
  have hBridge31 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) = N3.frac (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291) (40222574028026308300148306766780361683602888447495891717299765160770215433090440999507755974854461169297923934057111505888043533679202160260585156455842817849563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260424413483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61401157931 : Int) * (61401157931 : Int) * (5109518529069964552191289 : Int) = (3770102195267604200761 : Int) * 2260424413483 * 2260424413483 := rfl
  have hBridge36 : (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) = N3.frac (3770102195267604200761) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G008082F00LogY ^ 2) = (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogY) := pow_two q11EdgeS000G008082F00LogY
  have hBridge38 : (q11EdgeS000G008082F00LogY ^ 2) = N3.frac (3770102195267604200761) (5109518529069964552191289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109518529069964552191289 - (3770102195267604200761 : Int) * 1) * (5109518529069964552191289 : Int) = (5105748426874696947990528 : Int) * 1 * 5109518529069964552191289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2)) = N3.frac (5105748426874696947990528) (5109518529069964552191289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40222574028026308300148306766780361683602888447495891717299765160770215433090440999507755974854461169297923934057111505888043533679202160260585156455842817849563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109518529069964552191289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40192895455812581964877618918548486215671621242001472272416494795221595927165354109483882217968486693349189584384086201057421558731178695791554587449111426891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105748426874696947990528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * 5109518529069964552191289 * (40192895455812581964877618918548486215671621242001472272416494795221595927165354109483882217968486693349189584384086201057421558731178695791554587449111426891776 : Int) = (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * 40222574028026308300148306766780361683602888447495891717299765160770215433090440999507755974854461169297923934057111505888043533679202160260585156455842817849563 * (5105748426874696947990528 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))) = N3.frac (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291) (40192895455812581964877618918548486215671621242001472272416494795221595927165354109483882217968486693349189584384086201057421558731178695791554587449111426891776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40192895455812581964877618918548486215671621242001472272416494795221595927165354109483882217968486693349189584384086201057421558731178695791554587449111426891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * (20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 : Int) = (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * 1 * 40192895455812581964877618918548486215671621242001472272416494795221595927165354109483882217968486693349189584384086201057421558731178695791554587449111426891776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2)))) = N3.frac (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291) (20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G008082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G008082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G008082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G008082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290228196427 : Int) * 1099511627776 - (1160912785707 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G008082F00LogUp - q11EdgeS000G008082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160912785707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160912785707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160912785707 : Int) = (1 : Int) * 1099511627776 * (1160912785707 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G008082F00LogUp - q11EdgeS000G008082F00LogDown) / q11EdgeS000G008082F00LogDown) = N3.frac (1) (1160912785707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1482233205104687205424097794573438778996510935977231989427133915212820201986085609541138166320334196428056802860362648529271315468255001864 : Int) * 20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 - (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * 27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155) * (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) = (420439436401372040211657458406518842643356638599922117169008132736462740187463739650006017189000682170168179354213480501509874598641859282303761326906225441734309 : Int) * 27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 * 20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) = N3.frac (420439436401372040211657458406518842643356638599922117169008132736462740187463739650006017189000682170168179354213480501509874598641859282303761326906225441734309) (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G008082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((420439436401372040211657458406518842643356638599922117169008132736462740187463739650006017189000682170168179354213480501509874598641859282303761326906225441734309 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880) * (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 : Int) = (1574454680534321220762396237077395512389799215930258001114632663737678677910755234779570643495008889288643661422666830562166984571823288109831186773374604512419100929034867256213 : Int) * 7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogK : Rat) * L2.lo)) = N3.frac (1574454680534321220762396237077395512389799215930258001114632663737678677910755234779570643495008889288643661422666830562166984571823288109831186773374604512419100929034867256213) (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1482233205104687205424097794573438778996510935977231989427133915212820201986085609541138166320334196428056802860362648529271315468255001864 : Int) * 20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 + (176317450498762338967607342511087431319703392076053512345916616135769877881053576879745694994417579078552787288383248910452517358693757827291 : Int) * 27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155) * (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) = (420439436401372040347421895290565843648414292333459439285179744635023944693819534074548823157411936367572364499915016391995520810696960943352199693100418968748379 : Int) * 27276781210240474788465072246952215623224265664276591154203963084057532818188794270063447814749481564421744969580724122092802118043653374155 * 20096447727906290982438809459274243107835810621000736136208247397610797963582677054741941108984243346674594792192043100528710779365589347895777293724555713445888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) = N3.frac (420439436401372040347421895290565843648414292333459439285179744635023944693819534074548823157411936367572364499915016391995520810696960943352199693100418968748379) (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160912785707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((420439436401372040347421895290565843648414292333459439285179744635023944693819534074548823157411936367572364499915016391995520810696960943352199693100418968748379 : Int) * 1160912785707 + (1 : Int) * 7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880) * (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) = (420439436408036737704968854338357914949473819545633006096297749229124220710722269857606890234736434868371038405814895463034196718189193259028474764665547595088219 : Int) * 7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 * 1160912785707 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogUp - q11EdgeS000G008082F00LogDown) / q11EdgeS000G008082F00LogDown)) = N3.frac (420439436408036737704968854338357914949473819545633006096297749229124220710722269857606890234736434868371038405814895463034196718189193259028474764665547595088219) (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G008082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((420439436408036737704968854338357914949473819545633006096297749229124220710722269857606890234736434868371038405814895463034196718189193259028474764665547595088219 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880) * (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 : Int) = (1574454680534956815847208667750763092650155547361758687733136232173339739270215975436598969977178397716876789115125766874550014424168673065984615269537646375877117589176989701227 : Int) * 7737132375243922028238941641820583596516787089085283412440175248080157215979330666075647326958933688469718994993936593703553650055751898939874258083953949676666880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogUp - q11EdgeS000G008082F00LogDown) / q11EdgeS000G008082F00LogDown)) + ((q11EdgeS000G008082F00LogK : Rat) * L2.hi)) = N3.frac (1574454680534956815847208667750763092650155547361758687733136232173339739270215975436598969977178397716876789115125766874550014424168673065984615269537646375877117589176989701227) (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346118136772 : Int) * 737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 ≤ (1574454680534321220762396237077395512389799215930258001114632663737678677910755234779570643495008889288643661422666830562166984571823288109831186773374604512419100929034867256213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346468354070186629643393892032027694315844962686410966771213893708096744582715303228719425301449735318114655333501525356941259412424653532579266710088110061560757538838479372288 rfl
  have hInt114 : (1574454680534321220762396237077395512389799215930258001114632663737678677910755234779570643495008889288643661422666830562166984571823288109831186773374604512419100929034867256213 : Int) * 1099511627776 < ((2346118136772 : Int)+1) * 737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391402088820354640444700975847895515496012936892187381125378746985582799482696327981192619887352381883663660686885799329448058105404468909654225004766507026439242461161520627711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogK : Rat) * L2.lo))) = N3.frac (2346118136772) 1099511627776 := root129_rdn_cert (2346118136772 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346118136774 : Int)-1) * 737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 < (1574454680534956815847208667750763092650155547361758687733136232173339739270215975436598969977178397716876789115125766874550014424168673065984615269537646375877117589176989701227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307442097488185784868838967802820338541059249480332270832928754974911617893102657370171431993005122859524124178894179221627086396194084509795704577589723202952786559686674481151 rfl
  have hInt118 : (1574454680534956815847208667750763092650155547361758687733136232173339739270215975436598969977178397716876789115125766874550014424168673065984615269537646375877117589176989701227 : Int) * 1099511627776 ≤ (2346118136774 : Int) * 737870442890541270088094867879923209811857899578598347896592640693679544065411631209912045188802117201778316020387324686389317517829122442233491714854617088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430428345402355485219255900077102871270798650098266077063663885718767926172308973839740613195796994342254191841493145464762231121635037932437787137264893885047213440313325518848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogUp - q11EdgeS000G008082F00LogDown) / q11EdgeS000G008082F00LogDown)) + ((q11EdgeS000G008082F00LogK : Rat) * L2.hi))) = N3.frac (2346118136774) 1099511627776 := root129_rup_cert (2346118136774 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G008082F00LogPositive.lo = N3.frac (586529534193) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G008082F00LogPositive.hi = N3.frac (1173059068387) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346118136772 : Int) * 274877906944 = (586529534193 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogK : Rat) * L2.lo))) = q11EdgeS000G008082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346118136774 : Int) * 549755813888 = (1173059068387 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082F00LogY * q11EdgeS000G008082F00LogP6) / ((1 : Rat) - (q11EdgeS000G008082F00LogY ^ 2))))) + ((q11EdgeS000G008082F00LogUp - q11EdgeS000G008082F00LogDown) / q11EdgeS000G008082F00LogDown)) + ((q11EdgeS000G008082F00LogK : Rat) * L2.hi))) = q11EdgeS000G008082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G008082F00LogValue : QI := ⟨((586529534193 : Rat) / 274877906944), ((1173059068387 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082F00LogValue_exact : logI q11EdgeS000G008082F00LogArgument = q11EdgeS000G008082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082F00LogArgument q11EdgeS000G008082F00LogK q11EdgeS000G008082F00LogPositive q11EdgeS000G008082F00LogValue q11EdgeS000G008082F00LogK_exact q11EdgeS000G008082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00LogArgument = N3.frac (211186756993606182026275622363050175320151641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (211186756993606182026275622363050175320151641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211186756993606182026275622363050175320151640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F00LogPositive.lo = N3.frac (586529534193) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G008082F00LogPositive.hi = N3.frac (1173059068387) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082F00LogValue.lo = N3.frac (586529534193) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G008082F00LogValue.hi = N3.frac (1173059068387) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586529534193 : Int) * 274877906944 = (586529534193 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G008082F00LogPositive.lo = q11EdgeS000G008082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1173059068387 : Int) * 549755813888 = (1173059068387 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082F00LogPositive.hi = q11EdgeS000G008082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082F00AtanMagnitude : Rat := ((14532074339537414782629 : Rat) / 74648400950000000000)
def q11EdgeS000G008082F00AtanReduced : Rat := ((74648400950000000000 : Rat) / 14532074339537414782629)
def q11EdgeS000G008082F00AtanRatio : Rat := ((74648400950000000000 : Rat) / 14532074339537414782629)
def q11EdgeS000G008082F00AtanDown : Rat := ((1411993617 : Rat) / 274877906944)
def q11EdgeS000G008082F00AtanUp : Rat := ((5647974469 : Rat) / 1099511627776)
def q11EdgeS000G008082F00AtanIndex : Nat := 0
theorem q11EdgeS000G008082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082F00AtanArgument = q11EdgeS000G008082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082F00AtanArgument = N3.frac (14532074339537414782629) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (14532074339537414782629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532074339537414782629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082F00AtanMagnitude = N3.frac (14532074339537414782629) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532074339537414782629 : Int) * 74648400950000000000 = (14532074339537414782629 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082F00AtanArgument = q11EdgeS000G008082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082F00AtanMagnitude = q11EdgeS000G008082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G008082F00AtanMagnitude = N3.frac (14532074339537414782629) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (14532074339537414782629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14457425938587414782628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (14532074339537414782629 : Int) = (74648400950000000000 : Int) * 1 * (14532074339537414782629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082F00AtanMagnitude) = N3.frac (74648400950000000000) (14532074339537414782629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082F00AtanReduced = N3.frac (74648400950000000000) (14532074339537414782629) := rfl
  have hInt14 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 14532074339537414782629 = (74648400950000000000 : Int) * 14532074339537414782629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082F00AtanMagnitude) = q11EdgeS000G008082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082F00AtanIndex_exact : atIdx q11EdgeS000G008082F00AtanReduced = q11EdgeS000G008082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G008082F00AtanReduced = N3.frac (74648400950000000000) (14532074339537414782629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532074339537414782629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532074339537414782628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 14532074339537414782629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13934887131937414782628 rfl
  have hBridge13 : q11EdgeS000G008082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082F00AtanIndex]
theorem q11EdgeS000G008082F00AtanRatio_exact : (q11EdgeS000G008082F00AtanReduced - (q11EdgeS000G008082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082F00AtanReduced * ((q11EdgeS000G008082F00AtanIndex : Rat) / 4)) = q11EdgeS000G008082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G008082F00AtanReduced = N3.frac (74648400950000000000) (14532074339537414782629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 14532074339537414782629) * (14532074339537414782629 : Int) = (74648400950000000000 : Int) * 14532074339537414782629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082F00AtanReduced - ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (14532074339537414782629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532074339537414782629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082F00AtanReduced * ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082F00AtanReduced * ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (14532074339537414782629 : Int) = (74648400950000000000 : Int) * 14532074339537414782629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F00AtanReduced - ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F00AtanReduced * ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (14532074339537414782629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082F00AtanRatio = N3.frac (74648400950000000000) (14532074339537414782629) := rfl
  have hInt35 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532074339537414782629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 14532074339537414782629 = (74648400950000000000 : Int) * 14532074339537414782629 := rfl
  have hBridge38 : ((q11EdgeS000G008082F00AtanReduced - ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082F00AtanReduced * ((q11EdgeS000G008082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082F00AtanDown_exact : rdn q11EdgeS000G008082F00AtanRatio = q11EdgeS000G008082F00AtanDown := by
  have hBridge1 : q11EdgeS000G008082F00AtanRatio = N3.frac (74648400950000000000) (14532074339537414782629) := rfl
  have hInt2 : 0 < (14532074339537414782629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5647974468 : Int) * 14532074339537414782629 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2624723164185638083628 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((5647974468 : Int)+1) * 14532074339537414782629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11907351175351776699000 rfl
  have hBridge5 : (rdn q11EdgeS000G008082F00AtanRatio) = N3.frac (5647974468) 1099511627776 := root129_rdn_cert (5647974468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5647974468 : Int) * 274877906944 = (1411993617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082F00AtanRatio) = q11EdgeS000G008082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082F00AtanUp_exact : rup q11EdgeS000G008082F00AtanRatio = q11EdgeS000G008082F00AtanUp := by
  have hBridge1 : q11EdgeS000G008082F00AtanRatio = N3.frac (74648400950000000000) (14532074339537414782629) := rfl
  have hInt2 : 0 < (14532074339537414782629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5647974469 : Int)-1) * 14532074339537414782629 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2624723164185638083627 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (5647974469 : Int) * 14532074339537414782629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11907351175351776699001 rfl
  have hBridge5 : (rup q11EdgeS000G008082F00AtanRatio) = N3.frac (5647974469) 1099511627776 := root129_rup_cert (5647974469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082F00AtanUp = N3.frac (5647974469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5647974469 : Int) * 1099511627776 = (5647974469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082F00AtanRatio) = q11EdgeS000G008082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082F00AtanH0 : Rat := ((948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G008082F00AtanH1 : Rat := ((12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G008082F00AtanH2 : Rat := ((33214028287801790160459323450463190591888316512143179886444948714653117 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G008082F00AtanH3 : Rat := ((62797609683663250432031469651470464869943323591 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G008082F00AtanH4 : Rat := ((831118557451287518926295 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G008082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082F00AtanP1 : Rat := ((1993725974448742689 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G008082F00AtanP2 : Rat := ((3974943261191588585605178172930950721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G008082F00AtanP3 : Rat := ((7924947626797663081092509038356474506616869091868028769 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G008082F00AtanP4 : Rat := ((15800173929692421635508355356526543058539775285674283265980393268930419841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G008082F00AtanP5 : Rat := ((31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G008082F00AtanP6 : Rat := ((62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G008082F00AtanH6_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 6 0 = q11EdgeS000G008082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082F00AtanH5_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 5 1 = q11EdgeS000G008082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1993725974448742689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH6)) = q11EdgeS000G008082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F00AtanDown ^ 2) 5 0 q11EdgeS000G008082F00AtanH6 q11EdgeS000G008082F00AtanH5 q11EdgeS000G008082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f39fccd0f77fa8a1 : q11EdgeS000G008082F00AtanH4 = N3.frac (831118557451287518926295) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanH4_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 4 2 = q11EdgeS000G008082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH4 = N3.frac (831118557451287518926295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f39fccd0f77fa8a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1993725974448742689 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1993725974448742689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH5) = N3.frac (-1993725974448742689) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1993725974448742689 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831118557451287518926295 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH5)) = N3.frac (831118557451287518926295) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831118557451287518926295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831118557451287518926295 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH5)) = q11EdgeS000G008082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F00AtanDown ^ 2) 4 1 q11EdgeS000G008082F00AtanH5 q11EdgeS000G008082F00AtanH4 q11EdgeS000G008082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b7ce58ec04b0c2bd : q11EdgeS000G008082F00AtanH3 = N3.frac (62797609683663250432031469651470464869943323591) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanH3_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 3 3 = q11EdgeS000G008082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH3 = N3.frac (62797609683663250432031469651470464869943323591) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b7ce58ec04b0c2bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F00AtanH4 = N3.frac (831118557451287518926295) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f39fccd0f77fa8a1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1993725974448742689 : Int) * (831118557451287518926295 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-184113628426333504730429186760161556789695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH4) = N3.frac (-184113628426333504730429186760161556789695) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-184113628426333504730429186760161556789695 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62797609683663250432031469651470464869943323591 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH4)) = N3.frac (62797609683663250432031469651470464869943323591) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62797609683663250432031469651470464869943323591 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62797609683663250432031469651470464869943323591 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH4)) = q11EdgeS000G008082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F00AtanDown ^ 2) 3 2 q11EdgeS000G008082F00AtanH4 q11EdgeS000G008082F00AtanH3 q11EdgeS000G008082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6cd02e24301147c : q11EdgeS000G008082F00AtanH2 = N3.frac (33214028287801790160459323450463190591888316512143179886444948714653117) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanH2_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 2 4 = q11EdgeS000G008082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH2 = N3.frac (33214028287801790160459323450463190591888316512143179886444948714653117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b6cd02e24301147c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F00AtanH3 = N3.frac (62797609683663250432031469651470464869943323591) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b7ce58ec04b0c2bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1993725974448742689 : Int) * (62797609683663250432031469651470464869943323591 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-125201225559613314087827348998879606529083285361082054939822476199 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH3) = N3.frac (-125201225559613314087827348998879606529083285361082054939822476199) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-125201225559613314087827348998879606529083285361082054939822476199 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214028287801790160459323450463190591888316512143179886444948714653117 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH3)) = N3.frac (33214028287801790160459323450463190591888316512143179886444948714653117) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214028287801790160459323450463190591888316512143179886444948714653117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214028287801790160459323450463190591888316512143179886444948714653117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH3)) = q11EdgeS000G008082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F00AtanDown ^ 2) 2 3 q11EdgeS000G008082F00AtanH3 q11EdgeS000G008082F00AtanH2 q11EdgeS000G008082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8b4d78849fcc752 : q11EdgeS000G008082F00AtanH1 = N3.frac (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanH1_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 1 5 = q11EdgeS000G008082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH1 = N3.frac (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b8b4d78849fcc752
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F00AtanH2 = N3.frac (33214028287801790160459323450463190591888316512143179886444948714653117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b6cd02e24301147c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1993725974448742689 : Int) * (33214028287801790160459323450463190591888316512143179886444948714653117 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-66219670913465728772995622149274023694241780779116408885901896468755854699641491424811613 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH2) = N3.frac (-66219670913465728772995622149274023694241780779116408885901896468755854699641491424811613) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-66219670913465728772995622149274023694241780779116408885901896468755854699641491424811613 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH2)) = N3.frac (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH2)) = q11EdgeS000G008082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F00AtanDown ^ 2) 1 4 q11EdgeS000G008082F00AtanH2 q11EdgeS000G008082F00AtanH1 q11EdgeS000G008082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1cd1470191cc543d : q11EdgeS000G008082F00AtanH0 = N3.frac (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanH0_exact : hsum (-q11EdgeS000G008082F00AtanDown ^ 2) 0 6 = q11EdgeS000G008082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge8 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (-1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082F00AtanH0 = N3.frac (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1cd1470191cc543d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082F00AtanH1 = N3.frac (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b8b4d78849fcc752
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1993725974448742689 : Int) * (12547942955207693894227306453735321650005962579639829954691967462333582538978055185615453401321 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-8339053265232898514900232216151461056712555727134521686544524214729517268727164694370460139327932096972327230723 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH1) = N3.frac (-8339053265232898514900232216151461056712555727134521686544524214729517268727164694370460139327932096972327230723) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-8339053265232898514900232216151461056712555727134521686544524214729517268727164694370460139327932096972327230723 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH1)) = N3.frac (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082F00AtanDown ^ 2)) * q11EdgeS000G008082F00AtanH1)) = q11EdgeS000G008082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082F00AtanDown ^ 2) 0 5 q11EdgeS000G008082F00AtanH1 q11EdgeS000G008082F00AtanH0 q11EdgeS000G008082F00AtanH1_exact hBridge33
theorem q11EdgeS000G008082F00AtanP0_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_386426aebd2c4e34 : q11EdgeS000G008082F00AtanP1 = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanP1_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP1 = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_386426aebd2c4e34
  have hBridge2 : q11EdgeS000G008082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge10 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1993725974448742689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00AtanP0 * (q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1993725974448742689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1993725974448742689 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F00AtanP0 * (q11EdgeS000G008082F00AtanDown ^ 2)) = q11EdgeS000G008082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00AtanDown ^ 2) 0 q11EdgeS000G008082F00AtanP0 q11EdgeS000G008082F00AtanP1 q11EdgeS000G008082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a0b033bd01f40cce : q11EdgeS000G008082F00AtanP2 = N3.frac (3974943261191588585605178172930950721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanP2_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP2 = N3.frac (3974943261191588585605178172930950721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0b033bd01f40cce
  have hBridge2 : q11EdgeS000G008082F00AtanP1 = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_386426aebd2c4e34
  have hBridge3 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge10 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1993725974448742689 : Int) * (1993725974448742689 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (3974943261191588585605178172930950721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00AtanP1 * (q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (3974943261191588585605178172930950721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3974943261191588585605178172930950721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (3974943261191588585605178172930950721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F00AtanP1 * (q11EdgeS000G008082F00AtanDown ^ 2)) = q11EdgeS000G008082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00AtanDown ^ 2) 1 q11EdgeS000G008082F00AtanP1 q11EdgeS000G008082F00AtanP2 q11EdgeS000G008082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_845458c4aecd242d : q11EdgeS000G008082F00AtanP3 = N3.frac (7924947626797663081092509038356474506616869091868028769) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanP3_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP3 = N3.frac (7924947626797663081092509038356474506616869091868028769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_845458c4aecd242d
  have hBridge2 : q11EdgeS000G008082F00AtanP2 = N3.frac (3974943261191588585605178172930950721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0b033bd01f40cce
  have hBridge3 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge10 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3974943261191588585605178172930950721 : Int) * (1993725974448742689 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (7924947626797663081092509038356474506616869091868028769 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00AtanP2 * (q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (7924947626797663081092509038356474506616869091868028769) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7924947626797663081092509038356474506616869091868028769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (7924947626797663081092509038356474506616869091868028769 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F00AtanP2 * (q11EdgeS000G008082F00AtanDown ^ 2)) = q11EdgeS000G008082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00AtanDown ^ 2) 2 q11EdgeS000G008082F00AtanP2 q11EdgeS000G008082F00AtanP3 q11EdgeS000G008082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4bcffd9a513403e9 : q11EdgeS000G008082F00AtanP4 = N3.frac (15800173929692421635508355356526543058539775285674283265980393268930419841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanP4_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP4 = N3.frac (15800173929692421635508355356526543058539775285674283265980393268930419841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4bcffd9a513403e9
  have hBridge2 : q11EdgeS000G008082F00AtanP3 = N3.frac (7924947626797663081092509038356474506616869091868028769) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_845458c4aecd242d
  have hBridge3 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge10 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7924947626797663081092509038356474506616869091868028769 : Int) * (1993725974448742689 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (15800173929692421635508355356526543058539775285674283265980393268930419841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00AtanP3 * (q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (15800173929692421635508355356526543058539775285674283265980393268930419841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15800173929692421635508355356526543058539775285674283265980393268930419841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (15800173929692421635508355356526543058539775285674283265980393268930419841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F00AtanP3 * (q11EdgeS000G008082F00AtanDown ^ 2)) = q11EdgeS000G008082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00AtanDown ^ 2) 3 q11EdgeS000G008082F00AtanP3 q11EdgeS000G008082F00AtanP4 q11EdgeS000G008082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1456c5eb539d5225 : q11EdgeS000G008082F00AtanP5 = N3.frac (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanP5_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP5 = N3.frac (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1456c5eb539d5225
  have hBridge2 : q11EdgeS000G008082F00AtanP4 = N3.frac (15800173929692421635508355356526543058539775285674283265980393268930419841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4bcffd9a513403e9
  have hBridge3 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge10 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15800173929692421635508355356526543058539775285674283265980393268930419841 : Int) * (1993725974448742689 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00AtanP4 * (q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F00AtanP4 * (q11EdgeS000G008082F00AtanDown ^ 2)) = q11EdgeS000G008082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00AtanDown ^ 2) 4 q11EdgeS000G008082F00AtanP4 q11EdgeS000G008082F00AtanP5 q11EdgeS000G008082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa83453b7fb7c401 : q11EdgeS000G008082F00AtanP6 = N3.frac (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanP6_exact : (q11EdgeS000G008082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G008082F00AtanP6 = N3.frac (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aa83453b7fb7c401
  have hBridge2 : q11EdgeS000G008082F00AtanP5 = N3.frac (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1456c5eb539d5225
  have hBridge3 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1411993617 : Int) * (1411993617 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1993725974448742689 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082F00AtanDown ^ 2) = (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanDown) := pow_two q11EdgeS000G008082F00AtanDown
  have hBridge10 : (q11EdgeS000G008082F00AtanDown ^ 2) = N3.frac (1993725974448742689) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31501217164435643381550442995968796580895427131135511826367881685925089132503986887349292449 : Int) * (1993725974448742689 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082F00AtanP5 * (q11EdgeS000G008082F00AtanDown ^ 2)) = N3.frac (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082F00AtanP5 * (q11EdgeS000G008082F00AtanDown ^ 2)) = q11EdgeS000G008082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082F00AtanDown ^ 2) 5 q11EdgeS000G008082F00AtanP5 q11EdgeS000G008082F00AtanP6 q11EdgeS000G008082F00AtanP5_exact hBridge19
def q11EdgeS000G008082F00AtanSeries : QI := ⟨((1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Rat) / (5005 * 2 ^ 494)), ((1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G008082F00AtanShifted : QI := ⟨((1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Rat) / (5005 * 2 ^ 494)), ((1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G008082F00AtanPositive : QI := ⟨((7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G008082F00AtanValue : QI := ⟨((860730450693 : Rat) / 549755813888), ((430365225347 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7f3bf76edddfaf33 : q11EdgeS000G008082F00AtanSeries.lo = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03f4d95cc3a6841b : q11EdgeS000G008082F00AtanSeries.hi = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanSeries_exact : atser q11EdgeS000G008082F00AtanRatio = q11EdgeS000G008082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082F00AtanRatio q11EdgeS000G008082F00AtanDown q11EdgeS000G008082F00AtanUp q11EdgeS000G008082F00AtanH0 q11EdgeS000G008082F00AtanP6 q11EdgeS000G008082F00AtanSeries
    q11EdgeS000G008082F00AtanDown_exact q11EdgeS000G008082F00AtanUp_exact q11EdgeS000G008082F00AtanH0_exact q11EdgeS000G008082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00AtanDown = N3.frac (1411993617) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G008082F00AtanUp = N3.frac (5647974469) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082F00AtanH0 = N3.frac (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1cd1470191cc543d
  have hBridge7 : q11EdgeS000G008082F00AtanP6 = N3.frac (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aa83453b7fb7c401
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1411993617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1411993617 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1411993617 : Int) * (948102435047476923146949502177489555723674513639847675925819265515447950609382903172461411298028954674812513689527037 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (1338714586549194507438292250095942853765994229045044355259541368403440721156179919588444562931628568682017580001337295992922829 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanH0) = N3.frac (1338714586549194507438292250095942853765994229045044355259541368403440721156179919588444562931628568682017580001337295992922829) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1411993617 : Int) * (62804794887485912158340116370751365816005859186974194040643128996943384752714204265748212745143231901811655361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) = N3.frac (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) / (13 : Rat)) = N3.frac (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1338714586549194507438292250095942853765994229045044355259541368403440721156179919588444562931628568682017580001337295992922829 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanH0) - ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) / (13 : Rat))) = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1338714586549194507438292250095942853765994229045044355259541368403440721156179919588444562931628568682017580001337295992922829 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (88679969498124341144998937630538134026232269606608371529107536718591671781207579848470648125300291196108828105935830737 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1314955385878911071094304450394889056230206539129270126912518880533602803463987303043938138392573504409633116260284034595126764639827512095688402958417 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanH0) + ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) / (13 : Rat))) = N3.frac (1314955385878911071094304450394889056230206539129270126912518880533602803463987303043938138392573504409633116260284034595126764639827512095688402958417) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5647974469 : Int) * 274877906944 - (1411993617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G008082F00AtanUp - q11EdgeS000G008082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1314955385878911071094304450394889056230206539129270126912518880533602803463987303043938138392573504409633116260284034595126764639827512095688402958417 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanH0) + ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F00AtanUp - q11EdgeS000G008082F00AtanDown)) = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082F00AtanSeries.lo = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f3bf76edddfaf33
  have hBridge52 : q11EdgeS000G008082F00AtanSeries.hi = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03f4d95cc3a6841b
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanH0) - ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) / (13 : Rat))) = q11EdgeS000G008082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanH0) + ((q11EdgeS000G008082F00AtanDown * q11EdgeS000G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G008082F00AtanUp - q11EdgeS000G008082F00AtanDown)) = q11EdgeS000G008082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b146193a856796e : q11EdgeS000G008082F00AtanShifted.lo = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c867b2242108d847 : q11EdgeS000G008082F00AtanShifted.hi = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanShifted_exact : atanS q11EdgeS000G008082F00AtanReduced = q11EdgeS000G008082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082F00AtanReduced q11EdgeS000G008082F00AtanRatio q11EdgeS000G008082F00AtanIndex q11EdgeS000G008082F00AtanSeries q11EdgeS000G008082F00AtanShifted
    q11EdgeS000G008082F00AtanIndex_exact q11EdgeS000G008082F00AtanRatio_exact q11EdgeS000G008082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00AtanSeries.lo = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f3bf76edddfaf33
  have hBridge5 : q11EdgeS000G008082F00AtanSeries.hi = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03f4d95cc3a6841b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082F00AtanSeries.lo) = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082F00AtanSeries.hi) = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082F00AtanShifted.lo = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b146193a856796e
  have hBridge17 : q11EdgeS000G008082F00AtanShifted.hi = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c867b2242108d847
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082F00AtanSeries.lo) = q11EdgeS000G008082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082F00AtanSeries.hi) = q11EdgeS000G008082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bee69a920dccf13c : q11EdgeS000G008082F00AtanPositive.lo = N3.frac (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3cf1b8978d640b1 : q11EdgeS000G008082F00AtanPositive.hi = N3.frac (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082F00AtanPositive_exact : atanP q11EdgeS000G008082F00AtanMagnitude = q11EdgeS000G008082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082F00AtanMagnitude q11EdgeS000G008082F00AtanReduced q11EdgeS000G008082F00AtanShifted q11EdgeS000G008082F00AtanPositive
    q11EdgeS000G008082F00AtanReduced_exact q11EdgeS000G008082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00AtanMagnitude = N3.frac (14532074339537414782629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (14532074339537414782629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14457425938587414782628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082F00AtanShifted.lo = N3.frac (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b146193a856796e
  have hBridge24 : q11EdgeS000G008082F00AtanShifted.hi = N3.frac (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c867b2242108d847
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (1314955386111732051260673249575648458372892151573428527567880601602969744065529679812421761192419021774265861580707485516045946755497315689366249568337 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F00AtanShifted.hi) = N3.frac (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (1314955385878911071094304450326605479716650796447620944937004517333403955866898856966525335119257917138103279776961635538645540418823714454117813290927 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F00AtanShifted.lo) = N3.frac (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082F00AtanPositive.lo = N3.frac (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bee69a920dccf13c
  have hBridge46 : q11EdgeS000G008082F00AtanPositive.hi = N3.frac (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3cf1b8978d640b1
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082F00AtanShifted.hi) = q11EdgeS000G008082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082F00AtanShifted.lo) = q11EdgeS000G008082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082F00AtanValue_exact : atanI q11EdgeS000G008082F00AtanArgument = q11EdgeS000G008082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082F00AtanArgument q11EdgeS000G008082F00AtanMagnitude q11EdgeS000G008082F00AtanPositive q11EdgeS000G008082F00AtanValue
    q11EdgeS000G008082F00AtanMagnitude_exact q11EdgeS000G008082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00AtanArgument = N3.frac (14532074339537414782629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (14532074339537414782629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532074339537414782629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082F00AtanPositive.lo = N3.frac (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bee69a920dccf13c
  have hBridge10 : q11EdgeS000G008082F00AtanPositive.hi = N3.frac (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3cf1b8978d640b1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721460901386 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1220321855218035400747667610713746679883831381195216709163805295862705941788701539494657485249105334035400931909568582485704726240810439282022060845709442032894738432 rfl
  have hInt13 : (7644504821373509421553993837267107799890026193857622502479246061384772624216651632736593635299207109819676847050853683963254083834295620528656997946725531731540931507 : Int) * 1099511627776 < ((1721460901386 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3662287986760571198647611806509627495201085401316714731476844886301352043459088125724758779073637577106765877547506463636706873220076394454847417554290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G008082F00AtanPositive.lo) = N3.frac (1721460901386) 1099511627776 := root129_rdn_cert (1721460901386 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721460901388 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1220321882060466877924757394586509255054994781192046060130010974424568240801057279804301837583091075372266952405989485950315362366176165295098978678469607343075098623 rfl
  have hInt17 : (7644504821377950129360510783557404026907392936614931687171330116509138879858091708118809349611912296256052297928965846890421071872072359308220175105204930805010435149 : Int) * 1099511627776 ≤ (1721460901388 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3662287959918139721470522022636864920029922001319885380510639207739489744446732385415114426739651835769899857051085560172096237094710668441770499721530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G008082F00AtanPositive.hi) = N3.frac (1721460901388) 1099511627776 := root129_rup_cert (1721460901388 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082F00AtanValue.lo = N3.frac (860730450693) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G008082F00AtanValue.hi = N3.frac (430365225347) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721460901386 : Int) * 549755813888 = (860730450693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082F00AtanPositive.lo) = q11EdgeS000G008082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721460901388 : Int) * 274877906944 = (430365225347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082F00AtanPositive.hi) = q11EdgeS000G008082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082F00 : EV := ⟨⟨((239450058011 : Rat) / 1099511627776), ((239450058015 : Rat) / 1099511627776)⟩, ⟨((586529534193 : Rat) / 549755813888), ((1173059068387 : Rat) / 1099511627776)⟩, ⟨((860730450693 : Rat) / 549755813888), ((430365225347 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G008082F00AtU_exact : edge q11EdgeS000G008082F00U q11EdgeS000G008082Y = q11EdgeS000G008082F00 := by
  refine q11Edge082_exact q11EdgeS000G008082F00U q11EdgeS000G008082Y q11EdgeS000G008082F00LogArgument q11EdgeS000G008082F00AtanArgument q11EdgeS000G008082F00LogValue q11EdgeS000G008082F00AtanValue q11EdgeS000G008082F00
    q11EdgeS000G008082F00LogArgument_exact q11EdgeS000G008082F00AtanArgument_exact q11EdgeS000G008082F00LogValue_exact q11EdgeS000G008082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082F00U = N3.frac (14532074339537414782629) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (14532074339537414782629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532074339537414782629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082F00LogValue.lo = N3.frac (586529534193) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G008082F00LogValue.hi = N3.frac (1173059068387) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586529534193 : Int) * (549755813888 : Int) = (586529534193 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) = N3.frac (586529534193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1173059068387 : Int) * (1099511627776 : Int) = (1173059068387 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) = N3.frac (1173059068387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082F00AtanValue.lo = N3.frac (860730450693) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G008082F00AtanValue.hi = N3.frac (430365225347) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586529534193 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36773720305 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) - (1 : Rat)) = N3.frac (36773720305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549779180722131229989507432448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532074339537414782629 : Int) * (36773720305 : Int) * (549779180722131229989507432448000 : Int) = (106879687442723298859834243716369 : Int) * 5000212520118395605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) - (1 : Rat))) = N3.frac (106879687442723298859834243716369) (549779180722131229989507432448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (860730450693 : Int) * (4295149849391650234293026816 : Int) = (100393987176883233372421875 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.lo) = N3.frac (100393987176883233372421875) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549779180722131229989507432448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549779180722131229989507432448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((106879687442723298859834243716369 : Int) * 4295149849391650234293026816 + (100393987176883233372421875 : Int) * 549779180722131229989507432448000) * (549779180722131229989507432448000 : Int) = (119730117801364352731504243716369 : Int) * 549779180722131229989507432448000 * 4295149849391650234293026816 := rfl
  have hBridge57 : ((q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.lo)) = N3.frac (119730117801364352731504243716369) (549779180722131229989507432448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1173059068387 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73547440611 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) - (1 : Rat)) = N3.frac (73547440611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532074339537414782629 : Int) * (73547440611 : Int) * (5497791807221312299895074324480000 : Int) = (1068796874441765062937879851946319 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) - (1 : Rat))) = N3.frac (1068796874441765062937879851946319) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (126327936746813242185089024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (430365225347 : Int) * (126327936746813242185089024 : Int) = (2952764328735290338203125 : Int) * 1000042504023679121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.hi) = N3.frac (2952764328735290338203125) (126327936746813242185089024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (126327936746813242185089024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1068796874441765062937879851946319 : Int) * 126327936746813242185089024 + (2952764328735290338203125 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (1197301178028324898456479851946319 : Int) * 5497791807221312299895074324480000 * 126327936746813242185089024 := rfl
  have hBridge77 : ((q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.hi)) = N3.frac (1197301178028324898456479851946319) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549779180722131229989507432448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (239450058011 : Int) * 549779180722131229989507432448000 ≤ (119730117801364352731504243716369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435977812934525264647435105337344 rfl
  have hInt80 : (119730117801364352731504243716369 : Int) * 1099511627776 < ((239450058011 : Int)+1) * 549779180722131229989507432448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113801367787605965342072327110655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.lo))) = N3.frac (239450058011) 1099511627776 := root129_rdn_cert (239450058011 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((239450058015 : Int)-1) * 5497791807221312299895074324480000 < (1197301178028324898456479851946319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4008740989386758798866825078636543 rfl
  have hInt84 : (1197301178028324898456479851946319 : Int) * 1099511627776 ≤ (239450058015 : Int) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1489050817834553501028249245843456 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.hi))) = N3.frac (239450058015) 1099511627776 := root129_rup_cert (239450058015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082F00.g.lo = N3.frac (239450058011) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (239450058011 : Int) * 1099511627776 = (239450058011 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.lo))) = q11EdgeS000G008082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082F00.g.hi = N3.frac (239450058015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (239450058015 : Int) * 1099511627776 = (239450058015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082F00AtanValue.hi))) = q11EdgeS000G008082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082F00.l.lo = N3.frac (586529534193) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586529534193 : Int) * 549755813888 = (586529534193 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.lo) = q11EdgeS000G008082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082F00.l.hi = N3.frac (1173059068387) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1173059068387 : Int) * 1099511627776 = (1173059068387 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082F00LogValue.hi) = q11EdgeS000G008082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082F00.a.lo = N3.frac (860730450693) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860730450693 : Int) * 549755813888 = (860730450693 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G008082F00AtanValue.lo = q11EdgeS000G008082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082F00.a.hi = N3.frac (430365225347) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430365225347 : Int) * 274877906944 = (430365225347 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G008082F00AtanValue.hi = q11EdgeS000G008082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082F00_exact : edge (q11EdgeS000G008082X + frequencyEdge 0) q11EdgeS000G008082Y = q11EdgeS000G008082F00 := by
  rw [q11EdgeS000G008082F00U_exact]
  exact q11EdgeS000G008082F00AtU_exact

end Li2Lean.P0.Q11Data
end
