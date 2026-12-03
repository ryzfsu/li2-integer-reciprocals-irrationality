/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082F04U : Rat := ((55328741446772184941 : Rat) / 8017826439554045000)
def q11EdgeS001G021082F04LogArgument : Rat := ((3062017499137089151890763798955107173481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082F04AtanArgument : Rat := ((55328741446772184941 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082F04U_exact : q11EdgeS001G021082X + frequencyEdge 4 = q11EdgeS001G021082F04U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 2 + (9 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (55328741446772184941 : Int) * 8017826439554045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G021082X + frequencyEdge 4) = N3.frac (55328741446772184941) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082F04U = N3.frac (55328741446772184941) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55328741446772184941 : Int) * 8017826439554045000 = (55328741446772184941 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X + frequencyEdge 4) = q11EdgeS001G021082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082F04LogArgument_exact : q11EdgeS001G021082F04U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082F04LogArgument := by
  have hBridge1 : q11EdgeS001G021082F04U = N3.frac (55328741446772184941) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55328741446772184941 : Int) * (55328741446772184941 : Int) * (64285540814811894020098475862025000000 : Int) = (3061269630083766212814763798955107173481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082F04U * q11EdgeS001G021082F04U) = N3.frac (3061269630083766212814763798955107173481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04U ^ 2) = (q11EdgeS001G021082F04U * q11EdgeS001G021082F04U) := pow_two q11EdgeS001G021082F04U
  have hBridge8 : (q11EdgeS001G021082F04U ^ 2) = N3.frac (3061269630083766212814763798955107173481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3061269630083766212814763798955107173481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (3062017499137089151890763798955107173481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082F04U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (3062017499137089151890763798955107173481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082F04LogArgument = N3.frac (3062017499137089151890763798955107173481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3062017499137089151890763798955107173481 : Int) * 64285540814811894020098475862025000000 = (3062017499137089151890763798955107173481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082F04U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082F04AtanArgument_exact : q11EdgeS001G021082F04U / q11EdgeS001G021082Y = q11EdgeS001G021082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G021082F04U = N3.frac (55328741446772184941) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55328741446772184941 : Int) * 1603565287910809 * (864794226000000000 : Int) = (55328741446772184941 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082F04U / q11EdgeS001G021082Y) = N3.frac (55328741446772184941) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082F04AtanArgument = N3.frac (55328741446772184941) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55328741446772184941 : Int) * 864794226000000000 = (55328741446772184941 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082F04U / q11EdgeS001G021082Y) = q11EdgeS001G021082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082F04LogK : Int := 6
def q11EdgeS001G021082F04LogDown : Rat := ((818303142627 : Rat) / 1099511627776)
def q11EdgeS001G021082F04LogUp : Rat := ((204575785657 : Rat) / 274877906944)
def q11EdgeS001G021082F04LogY : Rat := ((-281208485149 : Rat) / 1917814770403)
theorem q11EdgeS001G021082F04LogK_exact : logRed q11EdgeS001G021082F04LogArgument = q11EdgeS001G021082F04LogK := by
  have hBridge1 : q11EdgeS001G021082F04LogArgument = N3.frac (3062017499137089151890763798955107173481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3213863079308085275089428743930304921 : Int) * 3062017499137089151890763798955107173481 + (-153081157347976231215452426750058546911 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082F04LogArgument.num = (3062017499137089151890763798955107173481 : Int) ∧ q11EdgeS001G021082F04LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (3213863079308085275089428743930304921) (-153081157347976231215452426750058546911) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3062017499137089151890763798955107173481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3062017499137089151890763798955107173481 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3062017499137089151890763798955107173481 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4114274612147961217286302455169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3062017499137089151890763798955107173481 : Int) * 1 * (4114274612147961217286302455169600000000 : Int) = (3062017499137089151890763798955107173481 : Int) * 64285540814811894020098475862025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082F04LogArgument / pow2z (6 : Int)) = N3.frac (3062017499137089151890763798955107173481) (4114274612147961217286302455169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4114274612147961217286302455169600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4114274612147961217286302455169599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3062017499137089151890763798955107173481 : Int) * 3 ≤ (4 : Int) * 4114274612147961217286302455169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7271045951180577413472918423813078479557 rfl
  have hBridge42 : (q11EdgeS001G021082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4114274612147961217286302455169600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4114274612147961217286302455169599999999 rfl
  have hInt45 : (2 : Int) * 4114274612147961217286302455169600000000 ≤ (3062017499137089151890763798955107173481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957503273115345021099686486526121520443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 125 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G021082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3062017499137089151890763798955107173481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G021082F04LogDown_exact : rdn (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK) = q11EdgeS001G021082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogArgument = N3.frac (3062017499137089151890763798955107173481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114274612147961217286302455169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3062017499137089151890763798955107173481 : Int) * 1 * (4114274612147961217286302455169600000000 : Int) = (3062017499137089151890763798955107173481 : Int) * 64285540814811894020098475862025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK) = N3.frac (3062017499137089151890763798955107173481) (4114274612147961217286302455169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4114274612147961217286302455169600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818303142627 : Int) * 4114274612147961217286302455169600000000 ≤ (3062017499137089151890763798955107173481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3659353953547316862954033988089530208256 rfl
  have hInt18 : (3062017499137089151890763798955107173481 : Int) * 1099511627776 < ((818303142627 : Int)+1) * 4114274612147961217286302455169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454920658600644354332268467080069791743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK)) = N3.frac (818303142627) 1099511627776 := root129_rdn_cert (818303142627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082F04LogDown = N3.frac (818303142627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818303142627 : Int) * 1099511627776 = (818303142627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK)) = q11EdgeS001G021082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082F04LogUp_exact : rup (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK) = q11EdgeS001G021082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogArgument = N3.frac (3062017499137089151890763798955107173481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4114274612147961217286302455169600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3062017499137089151890763798955107173481 : Int) * 1 * (4114274612147961217286302455169600000000 : Int) = (3062017499137089151890763798955107173481 : Int) * 64285540814811894020098475862025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK) = N3.frac (3062017499137089151890763798955107173481) (4114274612147961217286302455169600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4114274612147961217286302455169600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818303142628 : Int)-1) * 4114274612147961217286302455169600000000 < (3062017499137089151890763798955107173481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3659353953547316862954033988089530208255 rfl
  have hInt18 : (3062017499137089151890763798955107173481 : Int) * 1099511627776 ≤ (818303142628 : Int) * 4114274612147961217286302455169600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454920658600644354332268467080069791744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK)) = N3.frac (818303142628) 1099511627776 := root129_rup_cert (818303142628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082F04LogUp = N3.frac (204575785657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818303142628 : Int) * 274877906944 = (204575785657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082F04LogArgument / pow2z q11EdgeS001G021082F04LogK)) = q11EdgeS001G021082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082F04LogY_exact : logCoordinate q11EdgeS001G021082F04LogDown = q11EdgeS001G021082F04LogY := by
  have hBridge1 : q11EdgeS001G021082F04LogDown = N3.frac (818303142627) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818303142627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281208485149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082F04LogDown - (1 : Rat)) = N3.frac (-281208485149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818303142627 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917814770403 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082F04LogDown + (1 : Rat)) = N3.frac (1917814770403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281208485149 : Int) * 1099511627776 * (1917814770403 : Int) = (-281208485149 : Int) * 1099511627776 * (1917814770403 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082F04LogDown - (1 : Rat)) / (q11EdgeS001G021082F04LogDown + (1 : Rat))) = N3.frac (-281208485149) (1917814770403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082F04LogDown = ((q11EdgeS001G021082F04LogDown - (1 : Rat)) / (q11EdgeS001G021082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082F04LogDown = N3.frac (-281208485149) (1917814770403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt23 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281208485149 : Int) * 1917814770403 = (-281208485149 : Int) * 1917814770403 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082F04LogDown = q11EdgeS001G021082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082F04LogH0 : Rat := ((335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316 : Rat) / 333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255)
def q11EdgeS001G021082F04LogH1 : Rat := ((30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861 : Rat) / 90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695)
def q11EdgeS001G021082F04LogH2 : Rat := ((5002715630580971464342910933745354036800089247943081400772979006458840104096 : Rat) / 24628907835428451471648715152066609767561483094881152556559227796821673744855)
def q11EdgeS001G021082F04LogH3 : Rat := ((194577144406689369699665924962607355829773217066025 : Rat) / 1339250542633721753210502502422620042435063348484819)
def q11EdgeS001G021082F04LogH4 : Rat := ((41169852338413185834576308 : Rat) / 364123335864015248873458491)
def q11EdgeS001G021082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082F04LogP1 : Rat := ((79078212119795353552201 : Rat) / 3678013493575911604782409)
def q11EdgeS001G021082F04LogP2 : Rat := ((6253363632063348743982734221920836748831944401 : Rat) / 13527783258926482355661641438612323660960235843281)
def q11EdgeS001G021082F04LogP3 : Rat := ((494504815758519396600105013277242487437720048175094102735917083176601 : Rat) / 49755369364501922164946899297104262156689864838143742538503490498629643929)
def q11EdgeS001G021082F04LogP4 : Rat := ((39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801 : Rat) / 183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961)
def q11EdgeS001G021082F04LogP5 : Rat := ((3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001 : Rat) / 673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049)
def q11EdgeS001G021082F04LogP6 : Rat := ((244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201 : Rat) / 2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041)
theorem q11EdgeS001G021082F04LogH6_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 6 0 = q11EdgeS001G021082F04LogH6 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082F04LogH5_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 5 1 = q11EdgeS001G021082F04LogH5 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79078212119795353552201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3678013493575911604782409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH6)) = q11EdgeS001G021082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 5 0 q11EdgeS001G021082F04LogH6 q11EdgeS001G021082F04LogH5 q11EdgeS001G021082F04LogH6_exact hBridge32
theorem q11EdgeS001G021082F04LogH4_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 4 2 = q11EdgeS001G021082F04LogH4 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH4 = N3.frac (41169852338413185834576308) (364123335864015248873458491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40458148429335027652606499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79078212119795353552201 : Int) * (1 : Int) * (40458148429335027652606499 : Int) = (79078212119795353552201 : Int) * 3678013493575911604782409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH5) = N3.frac (79078212119795353552201) (40458148429335027652606499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40458148429335027652606499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364123335864015248873458491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40458148429335027652606499 + (79078212119795353552201 : Int) * 9) * (364123335864015248873458491 : Int) = (41169852338413185834576308 : Int) * 9 * 40458148429335027652606499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH5)) = N3.frac (41169852338413185834576308) (364123335864015248873458491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364123335864015248873458491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364123335864015248873458491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41169852338413185834576308 : Int) * 364123335864015248873458491 = (41169852338413185834576308 : Int) * 364123335864015248873458491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH5)) = q11EdgeS001G021082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 4 1 q11EdgeS001G021082F04LogH5 q11EdgeS001G021082F04LogH4 q11EdgeS001G021082F04LogH5_exact hBridge32
theorem q11EdgeS001G021082F04LogH3_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 3 3 = q11EdgeS001G021082F04LogH3 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH3 = N3.frac (194577144406689369699665924962607355829773217066025) (1339250542633721753210502502422620042435063348484819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F04LogH4 = N3.frac (41169852338413185834576308) (364123335864015248873458491) := rfl
  have hInt19 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364123335864015248873458491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1339250542633721753210502502422620042435063348484819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79078212119795353552201 : Int) * (41169852338413185834576308 : Int) * (1339250542633721753210502502422620042435063348484819 : Int) = (3255638316157690669594138902233064053335595853908 : Int) * 3678013493575911604782409 * 364123335864015248873458491 := rfl
  have hBridge23 : ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH4) = N3.frac (3255638316157690669594138902233064053335595853908) (1339250542633721753210502502422620042435063348484819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339250542633721753210502502422620042435063348484819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1339250542633721753210502502422620042435063348484819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1339250542633721753210502502422620042435063348484819 + (3255638316157690669594138902233064053335595853908 : Int) * 7) * (1339250542633721753210502502422620042435063348484819 : Int) = (194577144406689369699665924962607355829773217066025 : Int) * 7 * 1339250542633721753210502502422620042435063348484819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH4)) = N3.frac (194577144406689369699665924962607355829773217066025) (1339250542633721753210502502422620042435063348484819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1339250542633721753210502502422620042435063348484819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1339250542633721753210502502422620042435063348484819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194577144406689369699665924962607355829773217066025 : Int) * 1339250542633721753210502502422620042435063348484819 = (194577144406689369699665924962607355829773217066025 : Int) * 1339250542633721753210502502422620042435063348484819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH4)) = q11EdgeS001G021082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 3 2 q11EdgeS001G021082F04LogH4 q11EdgeS001G021082F04LogH3 q11EdgeS001G021082F04LogH4_exact hBridge32
theorem q11EdgeS001G021082F04LogH2_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 2 4 = q11EdgeS001G021082F04LogH2 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH2 = N3.frac (5002715630580971464342910933745354036800089247943081400772979006458840104096) (24628907835428451471648715152066609767561483094881152556559227796821673744855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F04LogH3 = N3.frac (194577144406689369699665924962607355829773217066025) (1339250542633721753210502502422620042435063348484819) := rfl
  have hInt19 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1339250542633721753210502502422620042435063348484819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4925781567085690294329743030413321953512296618976230511311845559364334748971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79078212119795353552201 : Int) * (194577144406689369699665924962607355829773217066025 : Int) * (4925781567085690294329743030413321953512296618976230511311845559364334748971 : Int) = (15386812699056234002633580666406416657558525793370177892226689418901071025 : Int) * 3678013493575911604782409 * 1339250542633721753210502502422620042435063348484819 := rfl
  have hBridge23 : ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH3) = N3.frac (15386812699056234002633580666406416657558525793370177892226689418901071025) (4925781567085690294329743030413321953512296618976230511311845559364334748971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4925781567085690294329743030413321953512296618976230511311845559364334748971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24628907835428451471648715152066609767561483094881152556559227796821673744855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4925781567085690294329743030413321953512296618976230511311845559364334748971 + (15386812699056234002633580666406416657558525793370177892226689418901071025 : Int) * 5) * (24628907835428451471648715152066609767561483094881152556559227796821673744855 : Int) = (5002715630580971464342910933745354036800089247943081400772979006458840104096 : Int) * 5 * 4925781567085690294329743030413321953512296618976230511311845559364334748971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH3)) = N3.frac (5002715630580971464342910933745354036800089247943081400772979006458840104096) (24628907835428451471648715152066609767561483094881152556559227796821673744855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24628907835428451471648715152066609767561483094881152556559227796821673744855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24628907835428451471648715152066609767561483094881152556559227796821673744855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5002715630580971464342910933745354036800089247943081400772979006458840104096 : Int) * 24628907835428451471648715152066609767561483094881152556559227796821673744855 = (5002715630580971464342910933745354036800089247943081400772979006458840104096 : Int) * 24628907835428451471648715152066609767561483094881152556559227796821673744855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH3)) = q11EdgeS001G021082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 2 3 q11EdgeS001G021082F04LogH3 q11EdgeS001G021082F04LogH2 q11EdgeS001G021082F04LogH3_exact hBridge32
theorem q11EdgeS001G021082F04LogH1_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 1 5 = q11EdgeS001G021082F04LogH1 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH1 = N3.frac (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861) (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F04LogH2 = N3.frac (5002715630580971464342910933745354036800089247943081400772979006458840104096) (24628907835428451471648715152066609767561483094881152556559227796821673744855) := rfl
  have hInt19 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24628907835428451471648715152066609767561483094881152556559227796821673744855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79078212119795353552201 : Int) * (5002715630580971464342910933745354036800089247943081400772979006458840104096 : Int) * (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) = (395605807810097832309828797092162012474337318641323481307474640861052512554371366938315030209915296 : Int) * 3678013493575911604782409 * 24628907835428451471648715152066609767561483094881152556559227796821673744855 := rfl
  have hBridge23 : ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH2) = N3.frac (395605807810097832309828797092162012474337318641323481307474640861052512554371366938315030209915296) (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 + (395605807810097832309828797092162012474337318641323481307474640861052512554371366938315030209915296 : Int) * 3) * (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) = (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861 : Int) * 3 * 90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH2)) = N3.frac (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861) (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861 : Int) * 90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 = (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861 : Int) * 90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH2)) = q11EdgeS001G021082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 1 4 q11EdgeS001G021082F04LogH2 q11EdgeS001G021082F04LogH1 q11EdgeS001G021082F04LogH2_exact hBridge32
theorem q11EdgeS001G021082F04LogH0_exact : hsum (q11EdgeS001G021082F04LogY ^ 2) 0 6 = q11EdgeS001G021082F04LogH0 := by
  have hBridge1 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt2 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge6 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge8 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F04LogH0 = N3.frac (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316) (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F04LogH1 = N3.frac (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861) (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695) := rfl
  have hInt19 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79078212119795353552201 : Int) * (30590757591391211760429604780524711650842241735159977919252870199317843126059182839659174607029333861 : Int) * (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) = (2419062417717274239618532404572781080818606317334613982095556145936316702885066338559725816541202398259287740409553120378061 : Int) * 3678013493575911604782409 * 90585455350743341784359327950297648915103713249555963313836186675370371840514434418162578730458255695 := rfl
  have hBridge23 : ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH1) = N3.frac (2419062417717274239618532404572781080818606317334613982095556145936316702885066338559725816541202398259287740409553120378061) (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 + (2419062417717274239618532404572781080818606317334613982095556145936316702885066338559725816541202398259287740409553120378061 : Int) * 1) * (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) = (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316 : Int) * 1 * 333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH1)) = N3.frac (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316) (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316 : Int) * 333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 = (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316 : Int) * 333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082F04LogY ^ 2) * q11EdgeS001G021082F04LogH1)) = q11EdgeS001G021082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 0 5 q11EdgeS001G021082F04LogH1 q11EdgeS001G021082F04LogH0 q11EdgeS001G021082F04LogH1_exact hBridge32
theorem q11EdgeS001G021082F04LogP0_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082F04LogP0 := by
  have hBridge1 : q11EdgeS001G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082F04LogP1_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082F04LogP1 := by
  have hBridge1 : q11EdgeS001G021082F04LogP1 = N3.frac (79078212119795353552201) (3678013493575911604782409) := rfl
  have hBridge2 : q11EdgeS001G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt4 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge8 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge10 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79078212119795353552201 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1 * 3678013493575911604782409 := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogP0 * (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79078212119795353552201 : Int) * 3678013493575911604782409 = (79078212119795353552201 : Int) * 3678013493575911604782409 := rfl
  have hBridge19 : (q11EdgeS001G021082F04LogP0 * (q11EdgeS001G021082F04LogY ^ 2)) = q11EdgeS001G021082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 0 q11EdgeS001G021082F04LogP0 q11EdgeS001G021082F04LogP1 q11EdgeS001G021082F04LogP0_exact hBridge19
theorem q11EdgeS001G021082F04LogP2_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082F04LogP2 := by
  have hBridge1 : q11EdgeS001G021082F04LogP2 = N3.frac (6253363632063348743982734221920836748831944401) (13527783258926482355661641438612323660960235843281) := rfl
  have hBridge2 : q11EdgeS001G021082F04LogP1 = N3.frac (79078212119795353552201) (3678013493575911604782409) := rfl
  have hBridge3 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt4 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge8 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge10 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge9.trans hBridge8
  have hInt11 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13527783258926482355661641438612323660960235843281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79078212119795353552201 : Int) * (79078212119795353552201 : Int) * (13527783258926482355661641438612323660960235843281 : Int) = (6253363632063348743982734221920836748831944401 : Int) * 3678013493575911604782409 * 3678013493575911604782409 := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogP1 * (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (6253363632063348743982734221920836748831944401) (13527783258926482355661641438612323660960235843281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13527783258926482355661641438612323660960235843281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13527783258926482355661641438612323660960235843281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6253363632063348743982734221920836748831944401 : Int) * 13527783258926482355661641438612323660960235843281 = (6253363632063348743982734221920836748831944401 : Int) * 13527783258926482355661641438612323660960235843281 := rfl
  have hBridge19 : (q11EdgeS001G021082F04LogP1 * (q11EdgeS001G021082F04LogY ^ 2)) = q11EdgeS001G021082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 1 q11EdgeS001G021082F04LogP1 q11EdgeS001G021082F04LogP2 q11EdgeS001G021082F04LogP1_exact hBridge19
theorem q11EdgeS001G021082F04LogP3_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082F04LogP3 := by
  have hBridge1 : q11EdgeS001G021082F04LogP3 = N3.frac (494504815758519396600105013277242487437720048175094102735917083176601) (49755369364501922164946899297104262156689864838143742538503490498629643929) := rfl
  have hBridge2 : q11EdgeS001G021082F04LogP2 = N3.frac (6253363632063348743982734221920836748831944401) (13527783258926482355661641438612323660960235843281) := rfl
  have hBridge3 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt4 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge8 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge10 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge9.trans hBridge8
  have hInt11 : (13527783258926482355661641438612323660960235843281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49755369364501922164946899297104262156689864838143742538503490498629643929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6253363632063348743982734221920836748831944401 : Int) * (79078212119795353552201 : Int) * (49755369364501922164946899297104262156689864838143742538503490498629643929 : Int) = (494504815758519396600105013277242487437720048175094102735917083176601 : Int) * 13527783258926482355661641438612323660960235843281 * 3678013493575911604782409 := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogP2 * (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (494504815758519396600105013277242487437720048175094102735917083176601) (49755369364501922164946899297104262156689864838143742538503490498629643929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49755369364501922164946899297104262156689864838143742538503490498629643929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49755369364501922164946899297104262156689864838143742538503490498629643929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494504815758519396600105013277242487437720048175094102735917083176601 : Int) * 49755369364501922164946899297104262156689864838143742538503490498629643929 = (494504815758519396600105013277242487437720048175094102735917083176601 : Int) * 49755369364501922164946899297104262156689864838143742538503490498629643929 := rfl
  have hBridge19 : (q11EdgeS001G021082F04LogP2 * (q11EdgeS001G021082F04LogY ^ 2)) = q11EdgeS001G021082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 2 q11EdgeS001G021082F04LogP2 q11EdgeS001G021082F04LogP3 q11EdgeS001G021082F04LogP2_exact hBridge19
theorem q11EdgeS001G021082F04LogP4_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082F04LogP4 := by
  have hBridge1 : q11EdgeS001G021082F04LogP4 = N3.frac (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801) (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961) := rfl
  have hBridge2 : q11EdgeS001G021082F04LogP3 = N3.frac (494504815758519396600105013277242487437720048175094102735917083176601) (49755369364501922164946899297104262156689864838143742538503490498629643929) := rfl
  have hBridge3 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt4 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge8 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge10 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge9.trans hBridge8
  have hInt11 : (49755369364501922164946899297104262156689864838143742538503490498629643929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494504815758519396600105013277242487437720048175094102735917083176601 : Int) * (79078212119795353552201 : Int) * (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 : Int) = (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801 : Int) * 49755369364501922164946899297104262156689864838143742538503490498629643929 * 3678013493575911604782409 := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogP3 * (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801) (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801 : Int) * 183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 = (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801 : Int) * 183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 := rfl
  have hBridge19 : (q11EdgeS001G021082F04LogP3 * (q11EdgeS001G021082F04LogY ^ 2)) = q11EdgeS001G021082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 3 q11EdgeS001G021082F04LogP3 q11EdgeS001G021082F04LogP4 q11EdgeS001G021082F04LogP3_exact hBridge19
theorem q11EdgeS001G021082F04LogP5_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082F04LogP5 := by
  have hBridge1 : q11EdgeS001G021082F04LogP5 = N3.frac (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001) (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049) := rfl
  have hBridge2 : q11EdgeS001G021082F04LogP4 = N3.frac (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801) (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961) := rfl
  have hBridge3 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt4 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge8 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge10 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge9.trans hBridge8
  have hInt11 : (183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39104556714812516887513031101927345421598901852146622068009483285663478700159427382355248801 : Int) * (79078212119795353552201 : Int) * (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 : Int) = (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001 : Int) * 183000919900491599564362278687469997808290329797082754169366033687616912809120069531641573192844961 * 3678013493575911604782409 := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogP4 * (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001) (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001 : Int) * 673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 = (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001 : Int) * 673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 := rfl
  have hBridge19 : (q11EdgeS001G021082F04LogP4 * (q11EdgeS001G021082F04LogY ^ 2)) = q11EdgeS001G021082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 4 q11EdgeS001G021082F04LogP4 q11EdgeS001G021082F04LogP5 q11EdgeS001G021082F04LogP4_exact hBridge19
theorem q11EdgeS001G021082F04LogP6_exact : (q11EdgeS001G021082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082F04LogP6 := by
  have hBridge1 : q11EdgeS001G021082F04LogP6 = N3.frac (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201) (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041) := rfl
  have hBridge2 : q11EdgeS001G021082F04LogP5 = N3.frac (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001) (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049) := rfl
  have hBridge3 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hInt4 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge8 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge10 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge9.trans hBridge8
  have hInt11 : (673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3092318430744511947837396738075075720603375952279999575920525937326156039439252582260731785252072773482572496161001 : Int) * (79078212119795353552201 : Int) * (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 : Int) = (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201 : Int) * 673079852730812673987426587184802295051121247500324003718843831279570553058001149439399042849660909267815667453068077091049 * 3678013493575911604782409 := rfl
  have hBridge15 : (q11EdgeS001G021082F04LogP5 * (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201) (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201 : Int) * 2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 = (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201 : Int) * 2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 := rfl
  have hBridge19 : (q11EdgeS001G021082F04LogP5 * (q11EdgeS001G021082F04LogY ^ 2)) = q11EdgeS001G021082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04LogY ^ 2) 5 q11EdgeS001G021082F04LogP5 q11EdgeS001G021082F04LogP6 q11EdgeS001G021082F04LogP5_exact hBridge19
def q11EdgeS001G021082F04LogPositive : QI := ⟨((1061989296999 : Rat) / 274877906944), ((4247957188063 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082F04LogPositive_exact : logPos q11EdgeS001G021082F04LogArgument q11EdgeS001G021082F04LogK = q11EdgeS001G021082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082F04LogArgument q11EdgeS001G021082F04LogK q11EdgeS001G021082F04LogDown q11EdgeS001G021082F04LogUp q11EdgeS001G021082F04LogY q11EdgeS001G021082F04LogH0 q11EdgeS001G021082F04LogP6 q11EdgeS001G021082F04LogPositive
    q11EdgeS001G021082F04LogDown_exact q11EdgeS001G021082F04LogUp_exact q11EdgeS001G021082F04LogY_exact q11EdgeS001G021082F04LogH0_exact q11EdgeS001G021082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04LogDown = N3.frac (818303142627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082F04LogUp = N3.frac (204575785657) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G021082F04LogY = N3.frac (-281208485149) (1917814770403) := rfl
  have hBridge7 : q11EdgeS001G021082F04LogH0 = N3.frac (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316) (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255) := rfl
  have hBridge8 : q11EdgeS001G021082F04LogP6 = N3.frac (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201) (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818303142627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818303142626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917814770403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917814770402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281208485149 : Int) * 1 < (0 : Int) * 1917814770403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281208485148 rfl
  have hBridge16 : q11EdgeS001G021082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082F04LogY) = N3.frac (281208485149) (1917814770403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281208485149) (1917814770403))
  have hInt18 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281208485149 : Int) * (335593589519469547863394693061049917131123623829994995822923252629323740466595635311062252027123352485828043129678251280447316 : Int) * (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) = (-94371764934485354396701171224383668971915258257480210283614830520779960272913789042959069294583812412702067499399858006345959295462910084 : Int) * 1917814770403 * 333174527101752273623776160656477136050305017512660381840827696483387423763710568972502526210582150087568755389268698160069255 := rfl
  have hBridge22 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0) = N3.frac (-94371764934485354396701171224383668971915258257480210283614830520779960272913789042959069294583812412702067499399858006345959295462910084) (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-94371764934485354396701171224383668971915258257480210283614830520779960272913789042959069294583812412702067499399858006345959295462910084 : Int) * (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) = (-188743529868970708793402342448767337943830516514960420567229661041559920545827578085918138589167624825404134998799716012691918590925820168 : Int) * 1 * 638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) = N3.frac (-188743529868970708793402342448767337943830516514960420567229661041559920545827578085918138589167624825404134998799716012691918590925820168) (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4747736071392990806216587967480751520696002141076435763289345320168880282414439897847975889064836548129047986023482862164865222002029376761907724465291898057523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281208485149 : Int) * (244535012808367213354644792161058080696437084083305373012551953485594230862390658816709463671782501650433450585802472325760274580953913201 : Int) * (4747736071392990806216587967480751520696002141076435763289345320168880282414439897847975889064836548129047986023482862164865222002029376761907724465291898057523 : Int) = (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * 1917814770403 * 2475596780598016409914074941807534060835064855903630686064735101442978268716180372078037129267383619657018486358671860766991831079146224761326557041 := rfl
  have hBridge32 : ((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) = N3.frac (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949) (4747736071392990806216587967480751520696002141076435763289345320168880282414439897847975889064836548129047986023482862164865222002029376761907724465291898057523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917814770403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281208485149 : Int) * (-281208485149 : Int) * (3678013493575911604782409 : Int) = (79078212119795353552201 : Int) * 1917814770403 * 1917814770403 := rfl
  have hBridge37 : (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) = N3.frac (79078212119795353552201) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082F04LogY ^ 2) = (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogY) := pow_two q11EdgeS001G021082F04LogY
  have hBridge39 : (q11EdgeS001G021082F04LogY ^ 2) = N3.frac (79078212119795353552201) (3678013493575911604782409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3678013493575911604782409 - (79078212119795353552201 : Int) * 1) * (3678013493575911604782409 : Int) = (3598935281456116251230208 : Int) * 1 * 3678013493575911604782409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2)) = N3.frac (3598935281456116251230208) (3678013493575911604782409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4747736071392990806216587967480751520696002141076435763289345320168880282414439897847975889064836548129047986023482862164865222002029376761907724465291898057523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3678013493575911604782409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4645658555691057203317484826861879426555346002742213569176357941120895727319435346175742812157064607434123618549795915843475243025947995475564109921037504741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3598935281456116251230208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * 3678013493575911604782409 * (4645658555691057203317484826861879426555346002742213569176357941120895727319435346175742812157064607434123618549795915843475243025947995475564109921037504741376 : Int) = (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * 4747736071392990806216587967480751520696002141076435763289345320168880282414439897847975889064836548129047986023482862164865222002029376761907724465291898057523 * (3598935281456116251230208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))) = N3.frac (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949) (4645658555691057203317484826861879426555346002742213569176357941120895727319435346175742812157064607434123618549795915843475243025947995475564109921037504741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4645658555691057203317484826861879426555346002742213569176357941120895727319435346175742812157064607434123618549795915843475243025947995475564109921037504741376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * (2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 : Int) = (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * 1 * 4645658555691057203317484826861879426555346002742213569176357941120895727319435346175742812157064607434123618549795915843475243025947995475564109921037504741376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2)))) = N3.frac (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949) (2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G021082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G021082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G021082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204575785657 : Int) * 1099511627776 - (818303142627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G021082F04LogUp - q11EdgeS001G021082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818303142627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818303142627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818303142627 : Int) = (1 : Int) * 1099511627776 * (818303142627 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082F04LogUp - q11EdgeS001G021082F04LogDown) / q11EdgeS001G021082F04LogDown) = N3.frac (1) (818303142627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-188743529868970708793402342448767337943830516514960420567229661041559920545827578085918138589167624825404134998799716012691918590925820168 : Int) * 2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 - (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * 638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765) * (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 : Int) = (-37737541603337924979583293080623916080571682685967446868158780020750061136915263193934833748691420067001404344678160997272244220456306291889035189375482027425803 : Int) * 638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 * 2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) = N3.frac (-37737541603337924979583293080623916080571682685967446868158780020750061136915263193934833748691420067001404344678160997272244220456306291889035189375482027425803) (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12183724430227668103335459970350426123645020968953215899691566789705718279007384492858212216789176626628723097812594193048054617234570491369057943613865984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37737541603337924979583293080623916080571682685967446868158780020750061136915263193934833748691420067001404344678160997272244220456306291889035189375482027425803 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840) * (12183724430227668103335459970350426123645020968953215899691566789705718279007384492858212216789176626628723097812594193048054617234570491369057943613865984000000000000000000000 : Int) = (47071753006048233978617353596302296969954181016133872536662809905109741860860713483749775140702770984467251078056721425455836014580186813069608923867019179769219736452958981093 : Int) * 127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogK : Rat) * L2.lo)) = N3.frac (47071753006048233978617353596302296969954181016133872536662809905109741860860713483749775140702770984467251078056721425455836014580186813069608923867019179769219736452958981093) (12183724430227668103335459970350426123645020968953215899691566789705718279007384492858212216789176626628723097812594193048054617234570491369057943613865984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-188743529868970708793402342448767337943830516514960420567229661041559920545827578085918138589167624825404134998799716012691918590925820168 : Int) * 2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 + (68765320517732256299578144506593092901650471336653043265632121402344664054906661042494969127994204625723982978470459889266041664632340698636843551949 : Int) * 638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765) * (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 : Int) = (-37737541595773739722632744887670320184846442466785895021126945261530527782657350147895101034016973462922041835848522869640493632637041708779477712525429236711413 : Int) * 638967029197775137658765510351266540429134711419161664345781279222771022609098250957344427924885095799160758961346817251927926820404259765 * 2322829277845528601658742413430939713277673001371106784588178970560447863659717673087871406078532303717061809274897957921737621512973997737782054960518752370688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) = N3.frac (-37737541595773739722632744887670320184846442466785895021126945261530527782657350147895101034016973462922041835848522869640493632637041708779477712525429236711413) (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818303142627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (42585203427168024363743610912900561410090671691803624384116614460274877500428157339944309111439758901479466503373129228565189727737856625192671007609510460129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37737541595773739722632744887670320184846442466785895021126945261530527782657350147895101034016973462922041835848522869640493632637041708779477712525429236711413 : Int) * 818303142627 + (1 : Int) * 127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840) * (42585203427168024363743610912900561410090671691803624384116614460274877500428157339944309111439758901479466503373129228565189727737856625192671007609510460129280 : Int) = (-12579180531872539042479919358034935487991702418453781153699524979280388718927509565209903773082870834137719580724330071683105728056647675230749185977766820145831 : Int) * 127755610281504073091230832738701684230272015075410873152349843380824632501284472019832927334319276704438399510119387685695569183213569875578013022828531380387840 * 818303142627 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogUp - q11EdgeS001G021082F04LogDown) / q11EdgeS001G021082F04LogDown)) = N3.frac (-12579180531872539042479919358034935487991702418453781153699524979280388718927509565209903773082870834137719580724330071683105728056647675230749185977766820145831) (42585203427168024363743610912900561410090671691803624384116614460274877500428157339944309111439758901479466503373129228565189727737856625192671007609510460129280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42585203427168024363743610912900561410090671691803624384116614460274877500428157339944309111439758901479466503373129228565189727737856625192671007609510460129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4061241476742556034445153323450142041215006989651071966563855596568572759669128164286070738929725542209574365937531397682684872411523497123019314537955328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12579180531872539042479919358034935487991702418453781153699524979280388718927509565209903773082870834137719580724330071683105728056647675230749185977766820145831 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 42585203427168024363743610912900561410090671691803624384116614460274877500428157339944309111439758901479466503373129228565189727737856625192671007609510460129280) * (4061241476742556034445153323450142041215006989651071966563855596568572759669128164286070738929725542209574365937531397682684872411523497123019314537955328000000000000000000000 : Int) = (15690584335594833303341444979164470276222569578767593027829464682387189452933809553081325289529991222216115501109922208679114802093233085292935165280319786729770394066046090249 : Int) * 42585203427168024363743610912900561410090671691803624384116614460274877500428157339944309111439758901479466503373129228565189727737856625192671007609510460129280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogUp - q11EdgeS001G021082F04LogDown) / q11EdgeS001G021082F04LogDown)) + ((q11EdgeS001G021082F04LogK : Rat) * L2.hi)) = N3.frac (15690584335594833303341444979164470276222569578767593027829464682387189452933809553081325289529991222216115501109922208679114802093233085292935165280319786729770394066046090249) (4061241476742556034445153323450142041215006989651071966563855596568572759669128164286070738929725542209574365937531397682684872411523497123019314537955328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12183724430227668103335459970350426123645020968953215899691566789705718279007384492858212216789176626628723097812594193048054617234570491369057943613865984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247957187996 : Int) * 12183724430227668103335459970350426123645020968953215899691566789705718279007384492858212216789176626628723097812594193048054617234570491369057943613865984000000000000000000000 ≤ (47071753006048233978617353596302296969954181016133872536662809905109741860860713483749775140702770984467251078056721425455836014580186813069608923867019179769219736452958981093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1822616678395946588688425082632252205353678181763093895544272496544798525719276060518874903409460890114922466428435263995489681392168679217443482029632384818653753322837639168 rfl
  have hInt115 : (47071753006048233978617353596302296969954181016133872536662809905109741860860713483749775140702770984467251078056721425455836014580186813069608923867019179769219736452958981093 : Int) * 1099511627776 < ((4247957187996 : Int)+1) * 12183724430227668103335459970350426123645020968953215899691566789705718279007384492858212216789176626628723097812594193048054617234570491369057943613865984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10361107751831721514647034887718173918291342787190122004147294293160919753288108432339337313379715736513800631384158929052564935842401812151614461584233599181346246677162360831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogK : Rat) * L2.lo))) = N3.frac (4247957187996) 1099511627776 := root129_rdn_cert (4247957187996 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4061241476742556034445153323450142041215006989651071966563855596568572759669128164286070738929725542209574365937531397682684872411523497123019314537955328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247957188063 : Int)-1) * 4061241476742556034445153323450142041215006989651071966563855596568572759669128164286070738929725542209574365937531397682684872411523497123019314537955328000000000000000000000 < (15690584335594833303341444979164470276222569578767593027829464682387189452933809553081325289529991222216115501109922208679114802093233085292935165280319786729770394066046090249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2409919000224222717349768180055824306331652397690676701785676560230882221482015699739708999831074863124031919531977348586206000872115094228576143220115482291307941918591156223 rfl
  have hInt119 : (15690584335594833303341444979164470276222569578767593027829464682387189452933809553081325289529991222216115501109922208679114802093233085292935165280319786729770394066046090249 : Int) * 1099511627776 ≤ (4247957188063 : Int) * 4061241476742556034445153323450142041215006989651071966563855596568572759669128164286070738929725542209574365937531397682684872411523497123019314537955328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1651322476518333317095385143394317734883354591960395264778179036337690538187112464546361739098650679085542446405554049096478871539408402894443171317839845708692058081408843776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogUp - q11EdgeS001G021082F04LogDown) / q11EdgeS001G021082F04LogDown)) + ((q11EdgeS001G021082F04LogK : Rat) * L2.hi))) = N3.frac (4247957188063) 1099511627776 := root129_rup_cert (4247957188063 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082F04LogPositive.lo = N3.frac (1061989296999) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G021082F04LogPositive.hi = N3.frac (4247957188063) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247957187996 : Int) * 274877906944 = (1061989296999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogK : Rat) * L2.lo))) = q11EdgeS001G021082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247957188063 : Int) * 1099511627776 = (4247957188063 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082F04LogY * q11EdgeS001G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F04LogY) * q11EdgeS001G021082F04LogP6) / ((1 : Rat) - (q11EdgeS001G021082F04LogY ^ 2))))) + ((q11EdgeS001G021082F04LogUp - q11EdgeS001G021082F04LogDown) / q11EdgeS001G021082F04LogDown)) + ((q11EdgeS001G021082F04LogK : Rat) * L2.hi))) = q11EdgeS001G021082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082F04LogValue : QI := ⟨((1061989296999 : Rat) / 274877906944), ((4247957188063 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082F04LogValue_exact : logI q11EdgeS001G021082F04LogArgument = q11EdgeS001G021082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082F04LogArgument q11EdgeS001G021082F04LogK q11EdgeS001G021082F04LogPositive q11EdgeS001G021082F04LogValue q11EdgeS001G021082F04LogK_exact q11EdgeS001G021082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04LogArgument = N3.frac (3062017499137089151890763798955107173481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (3062017499137089151890763798955107173481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3062017499137089151890763798955107173480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082F04LogPositive.lo = N3.frac (1061989296999) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G021082F04LogPositive.hi = N3.frac (4247957188063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G021082F04LogValue.lo = N3.frac (1061989296999) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G021082F04LogValue.hi = N3.frac (4247957188063) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061989296999 : Int) * 274877906944 = (1061989296999 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G021082F04LogPositive.lo = q11EdgeS001G021082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247957188063 : Int) * 1099511627776 = (4247957188063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G021082F04LogPositive.hi = q11EdgeS001G021082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082F04AtanMagnitude : Rat := ((55328741446772184941 : Rat) / 864794226000000000)
def q11EdgeS001G021082F04AtanReduced : Rat := ((864794226000000000 : Rat) / 55328741446772184941)
def q11EdgeS001G021082F04AtanRatio : Rat := ((864794226000000000 : Rat) / 55328741446772184941)
def q11EdgeS001G021082F04AtanDown : Rat := ((537046435 : Rat) / 34359738368)
def q11EdgeS001G021082F04AtanUp : Rat := ((17185485921 : Rat) / 1099511627776)
def q11EdgeS001G021082F04AtanIndex : Nat := 0
theorem q11EdgeS001G021082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082F04AtanArgument = q11EdgeS001G021082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082F04AtanArgument = N3.frac (55328741446772184941) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (55328741446772184941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55328741446772184941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082F04AtanMagnitude = N3.frac (55328741446772184941) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55328741446772184941 : Int) * 864794226000000000 = (55328741446772184941 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082F04AtanArgument = q11EdgeS001G021082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082F04AtanMagnitude = q11EdgeS001G021082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G021082F04AtanMagnitude = N3.frac (55328741446772184941) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (55328741446772184941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54463947220772184940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (55328741446772184941 : Int) = (864794226000000000 : Int) * 1 * (55328741446772184941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082F04AtanMagnitude) = N3.frac (864794226000000000) (55328741446772184941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082F04AtanReduced = N3.frac (864794226000000000) (55328741446772184941) := rfl
  have hInt14 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 55328741446772184941 = (864794226000000000 : Int) * 55328741446772184941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082F04AtanMagnitude) = q11EdgeS001G021082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082F04AtanIndex_exact : atIdx q11EdgeS001G021082F04AtanReduced = q11EdgeS001G021082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G021082F04AtanReduced = N3.frac (864794226000000000) (55328741446772184941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (55328741446772184941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55328741446772184940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (864794226000000000 : Int) * 8 < (1 : Int) * 55328741446772184941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48410387638772184940 rfl
  have hBridge13 : q11EdgeS001G021082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082F04AtanIndex]
theorem q11EdgeS001G021082F04AtanRatio_exact : (q11EdgeS001G021082F04AtanReduced - (q11EdgeS001G021082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082F04AtanReduced * ((q11EdgeS001G021082F04AtanIndex : Rat) / 4)) = q11EdgeS001G021082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G021082F04AtanReduced = N3.frac (864794226000000000) (55328741446772184941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 1 - (0 : Int) * 55328741446772184941) * (55328741446772184941 : Int) = (864794226000000000 : Int) * 55328741446772184941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082F04AtanReduced - ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (864794226000000000) (55328741446772184941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55328741446772184941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082F04AtanReduced * ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082F04AtanReduced * ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864794226000000000 : Int) * 1 * (55328741446772184941 : Int) = (864794226000000000 : Int) * 55328741446772184941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082F04AtanReduced - ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082F04AtanReduced * ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864794226000000000) (55328741446772184941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082F04AtanRatio = N3.frac (864794226000000000) (55328741446772184941) := rfl
  have hInt35 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (55328741446772184941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864794226000000000 : Int) * 55328741446772184941 = (864794226000000000 : Int) * 55328741446772184941 := rfl
  have hBridge38 : ((q11EdgeS001G021082F04AtanReduced - ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082F04AtanReduced * ((q11EdgeS001G021082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082F04AtanDown_exact : rdn q11EdgeS001G021082F04AtanRatio = q11EdgeS001G021082F04AtanDown := by
  have hBridge1 : q11EdgeS001G021082F04AtanRatio = N3.frac (864794226000000000) (55328741446772184941) := rfl
  have hInt2 : 0 < (55328741446772184941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17185485920 : Int) * 55328741446772184941 ≤ (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15722207624808469280 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 < ((17185485920 : Int)+1) * 55328741446772184941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39606533821963715660 rfl
  have hBridge5 : (rdn q11EdgeS001G021082F04AtanRatio) = N3.frac (17185485920) 1099511627776 := root129_rdn_cert (17185485920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17185485920 : Int) * 34359738368 = (537046435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082F04AtanRatio) = q11EdgeS001G021082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082F04AtanUp_exact : rup q11EdgeS001G021082F04AtanRatio = q11EdgeS001G021082F04AtanUp := by
  have hBridge1 : q11EdgeS001G021082F04AtanRatio = N3.frac (864794226000000000) (55328741446772184941) := rfl
  have hInt2 : 0 < (55328741446772184941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17185485921 : Int)-1) * 55328741446772184941 < (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15722207624808469279 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 ≤ (17185485921 : Int) * 55328741446772184941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39606533821963715661 rfl
  have hBridge5 : (rup q11EdgeS001G021082F04AtanRatio) = N3.frac (17185485921) 1099511627776 := root129_rup_cert (17185485921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082F04AtanUp = N3.frac (17185485921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17185485921 : Int) * 1099511627776 = (17185485921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082F04AtanRatio) = q11EdgeS001G021082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082F04AtanH0 : Rat := ((1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457 : Rat) / (693 * 2 ^ 350))
def q11EdgeS001G021082F04AtanH1 : Rat := ((448690746772905776765308101199835109517999359831258077784166214187430305637359867096991 : Rat) / (693 * 2 ^ 280))
def q11EdgeS001G021082F04AtanH2 : Rat := ((1140135707393418688611594871962671441916802858095591036558841149757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS001G021082F04AtanH3 : Rat := ((137959647278896404931359074785371634707340399 : Rat) / (693 * 2 ^ 140))
def q11EdgeS001G021082F04AtanH4 : Rat := ((12983912058031408454639 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G021082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082F04AtanP1 : Rat := ((288418873346209225 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G021082F04AtanP2 : Rat := ((83185446502296678113267677475100625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G021082F04AtanP3 : Rat := ((23992252758993768777911523534364872660300169178265625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G021082F04AtanP4 : Rat := ((6919818509786462638643173379924439024874010067050917495716853875390625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G021082F04AtanP5 : Rat := ((1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G021082F04AtanP6 : Rat := ((575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G021082F04AtanH6_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 6 0 = q11EdgeS001G021082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082F04AtanH5_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 5 1 = q11EdgeS001G021082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-288418873346209225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH6)) = q11EdgeS001G021082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F04AtanDown ^ 2) 5 0 q11EdgeS001G021082F04AtanH6 q11EdgeS001G021082F04AtanH5 q11EdgeS001G021082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_08650cc13c6461f9 : q11EdgeS001G021082F04AtanH4 = N3.frac (12983912058031408454639) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanH4_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 4 2 = q11EdgeS001G021082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH4 = N3.frac (12983912058031408454639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_08650cc13c6461f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-288418873346209225 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-288418873346209225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH5) = N3.frac (-288418873346209225) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-288418873346209225 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12983912058031408454639 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH5)) = N3.frac (12983912058031408454639) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12983912058031408454639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12983912058031408454639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH5)) = q11EdgeS001G021082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F04AtanDown ^ 2) 4 1 q11EdgeS001G021082F04AtanH5 q11EdgeS001G021082F04AtanH4 q11EdgeS001G021082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc837f3c60364af0 : q11EdgeS001G021082F04AtanH3 = N3.frac (137959647278896404931359074785371634707340399) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanH3_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 3 3 = q11EdgeS001G021082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH3 = N3.frac (137959647278896404931359074785371634707340399) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_cc837f3c60364af0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F04AtanH4 = N3.frac (12983912058031408454639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_08650cc13c6461f9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-288418873346209225 : Int) * (12983912058031408454639 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-3744805287403679556168860948586015844775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH4) = N3.frac (-3744805287403679556168860948586015844775) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-3744805287403679556168860948586015844775 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137959647278896404931359074785371634707340399 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH4)) = N3.frac (137959647278896404931359074785371634707340399) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137959647278896404931359074785371634707340399 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137959647278896404931359074785371634707340399 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH4)) = q11EdgeS001G021082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F04AtanDown ^ 2) 3 2 q11EdgeS001G021082F04AtanH4 q11EdgeS001G021082F04AtanH3 q11EdgeS001G021082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef158525569c18ae : q11EdgeS001G021082F04AtanH2 = N3.frac (1140135707393418688611594871962671441916802858095591036558841149757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanH2_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 2 4 = q11EdgeS001G021082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH2 = N3.frac (1140135707393418688611594871962671441916802858095591036558841149757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ef158525569c18ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F04AtanH3 = N3.frac (137959647278896404931359074785371634707340399) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_cc837f3c60364af0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-288418873346209225 : Int) * (137959647278896404931359074785371634707340399 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-39790166035419720359754309914491607246619357695961748348980775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH3) = N3.frac (-39790166035419720359754309914491607246619357695961748348980775) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-39790166035419720359754309914491607246619357695961748348980775 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1140135707393418688611594871962671441916802858095591036558841149757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH3)) = N3.frac (1140135707393418688611594871962671441916802858095591036558841149757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1140135707393418688611594871962671441916802858095591036558841149757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1140135707393418688611594871962671441916802858095591036558841149757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH3)) = q11EdgeS001G021082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F04AtanDown ^ 2) 2 3 q11EdgeS001G021082F04AtanH3 q11EdgeS001G021082F04AtanH2 q11EdgeS001G021082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3bdca4ac2a044542 : q11EdgeS001G021082F04AtanH1 = N3.frac (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991) (((693 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanH1_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 1 5 = q11EdgeS001G021082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH1 = N3.frac (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_3bdca4ac2a044542
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F04AtanH2 = N3.frac (1140135707393418688611594871962671441916802858095591036558841149757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ef158525569c18ae
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-288418873346209225 : Int) * (1140135707393418688611594871962671441916802858095591036558841149757 : Int) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (-65767331237638617087599276397757916396619989786151625002452462256584245043295981665 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH2) = N3.frac (-65767331237638617087599276397757916396619989786151625002452462256584245043295981665) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 280 : Nat) : Int) + (-65767331237638617087599276397757916396619989786151625002452462256584245043295981665 : Int) * 3) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991 : Int) * 3 * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH2)) = N3.frac (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991 : Int) * ((693 * 2 ^ 280 : Nat) : Int) = (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991 : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH2)) = q11EdgeS001G021082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F04AtanDown ^ 2) 1 4 q11EdgeS001G021082F04AtanH2 q11EdgeS001G021082F04AtanH1 q11EdgeS001G021082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fdf7735a7f52d301 : q11EdgeS001G021082F04AtanH0 = N3.frac (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457) (((693 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanH0_exact : hsum (-q11EdgeS001G021082F04AtanDown ^ 2) 0 6 = q11EdgeS001G021082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge8 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (-288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F04AtanH0 = N3.frac (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_fdf7735a7f52d301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F04AtanH1 = N3.frac (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_3bdca4ac2a044542
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-288418873346209225 : Int) * (448690746772905776765308101199835109517999359831258077784166214187430305637359867096991 : Int) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (-129410879665110746774758708017766714675629431971269606884331546625261161802987130419767416544895253941975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH1) = N3.frac (-129410879665110746774758708017766714675629431971269606884331546625261161802987130419767416544895253941975) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 350 : Nat) : Int) + (-129410879665110746774758708017766714675629431971269606884331546625261161802987130419767416544895253941975 : Int) * 1) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457 : Int) * 1 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH1)) = N3.frac (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457 : Int) * ((693 * 2 ^ 350 : Nat) : Int) = (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457 : Int) * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082F04AtanDown ^ 2)) * q11EdgeS001G021082F04AtanH1)) = q11EdgeS001G021082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F04AtanDown ^ 2) 0 5 q11EdgeS001G021082F04AtanH1 q11EdgeS001G021082F04AtanH0 q11EdgeS001G021082F04AtanH1_exact hBridge33
theorem q11EdgeS001G021082F04AtanP0_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11ad2c258f2fb146 : q11EdgeS001G021082F04AtanP1 = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanP1_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP1 = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_11ad2c258f2fb146
  have hBridge2 : q11EdgeS001G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge10 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (288418873346209225 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04AtanP0 * (q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288418873346209225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (288418873346209225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F04AtanP0 * (q11EdgeS001G021082F04AtanDown ^ 2)) = q11EdgeS001G021082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04AtanDown ^ 2) 0 q11EdgeS001G021082F04AtanP0 q11EdgeS001G021082F04AtanP1 q11EdgeS001G021082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ec7794372bd84de : q11EdgeS001G021082F04AtanP2 = N3.frac (83185446502296678113267677475100625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanP2_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP2 = N3.frac (83185446502296678113267677475100625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9ec7794372bd84de
  have hBridge2 : q11EdgeS001G021082F04AtanP1 = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_11ad2c258f2fb146
  have hBridge3 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge10 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288418873346209225 : Int) * (288418873346209225 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (83185446502296678113267677475100625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04AtanP1 * (q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (83185446502296678113267677475100625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83185446502296678113267677475100625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (83185446502296678113267677475100625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F04AtanP1 * (q11EdgeS001G021082F04AtanDown ^ 2)) = q11EdgeS001G021082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04AtanDown ^ 2) 1 q11EdgeS001G021082F04AtanP1 q11EdgeS001G021082F04AtanP2 q11EdgeS001G021082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b4554414bb99d53a : q11EdgeS001G021082F04AtanP3 = N3.frac (23992252758993768777911523534364872660300169178265625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanP3_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP3 = N3.frac (23992252758993768777911523534364872660300169178265625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_b4554414bb99d53a
  have hBridge2 : q11EdgeS001G021082F04AtanP2 = N3.frac (83185446502296678113267677475100625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9ec7794372bd84de
  have hBridge3 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge10 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83185446502296678113267677475100625 : Int) * (288418873346209225 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (23992252758993768777911523534364872660300169178265625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04AtanP2 * (q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (23992252758993768777911523534364872660300169178265625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23992252758993768777911523534364872660300169178265625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (23992252758993768777911523534364872660300169178265625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F04AtanP2 * (q11EdgeS001G021082F04AtanDown ^ 2)) = q11EdgeS001G021082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04AtanDown ^ 2) 2 q11EdgeS001G021082F04AtanP2 q11EdgeS001G021082F04AtanP3 q11EdgeS001G021082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_664ad8efdccd9724 : q11EdgeS001G021082F04AtanP4 = N3.frac (6919818509786462638643173379924439024874010067050917495716853875390625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanP4_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP4 = N3.frac (6919818509786462638643173379924439024874010067050917495716853875390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_664ad8efdccd9724
  have hBridge2 : q11EdgeS001G021082F04AtanP3 = N3.frac (23992252758993768777911523534364872660300169178265625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_b4554414bb99d53a
  have hBridge3 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge10 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23992252758993768777911523534364872660300169178265625 : Int) * (288418873346209225 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (6919818509786462638643173379924439024874010067050917495716853875390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04AtanP3 * (q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (6919818509786462638643173379924439024874010067050917495716853875390625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6919818509786462638643173379924439024874010067050917495716853875390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (6919818509786462638643173379924439024874010067050917495716853875390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F04AtanP3 * (q11EdgeS001G021082F04AtanDown ^ 2)) = q11EdgeS001G021082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04AtanDown ^ 2) 3 q11EdgeS001G021082F04AtanP3 q11EdgeS001G021082F04AtanP4 q11EdgeS001G021082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7081d8f34f54e30f : q11EdgeS001G021082F04AtanP5 = N3.frac (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanP5_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP5 = N3.frac (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7081d8f34f54e30f
  have hBridge2 : q11EdgeS001G021082F04AtanP4 = N3.frac (6919818509786462638643173379924439024874010067050917495716853875390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_664ad8efdccd9724
  have hBridge3 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge10 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6919818509786462638643173379924439024874010067050917495716853875390625 : Int) * (288418873346209225 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04AtanP4 * (q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F04AtanP4 * (q11EdgeS001G021082F04AtanDown ^ 2)) = q11EdgeS001G021082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04AtanDown ^ 2) 4 q11EdgeS001G021082F04AtanP4 q11EdgeS001G021082F04AtanP5 q11EdgeS001G021082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_80666eac88e83f16 : q11EdgeS001G021082F04AtanP6 = N3.frac (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanP6_exact : (q11EdgeS001G021082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G021082F04AtanP6 = N3.frac (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_80666eac88e83f16
  have hBridge2 : q11EdgeS001G021082F04AtanP5 = N3.frac (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7081d8f34f54e30f
  have hBridge3 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (537046435 : Int) * (537046435 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (288418873346209225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F04AtanDown ^ 2) = (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanDown) := pow_two q11EdgeS001G021082F04AtanDown
  have hBridge10 : (q11EdgeS001G021082F04AtanDown ^ 2) = N3.frac (288418873346209225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1995806258352856028307896460997515636115651543890866805686533503576919296902859853515625 : Int) * (288418873346209225 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F04AtanP5 * (q11EdgeS001G021082F04AtanDown ^ 2)) = N3.frac (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F04AtanP5 * (q11EdgeS001G021082F04AtanDown ^ 2)) = q11EdgeS001G021082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F04AtanDown ^ 2) 5 q11EdgeS001G021082F04AtanP5 q11EdgeS001G021082F04AtanP6 q11EdgeS001G021082F04AtanP5_exact hBridge19
def q11EdgeS001G021082F04AtanSeries : QI := ⟨((13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Rat) / (9009 * 2 ^ 455)), ((13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Rat) / (9009 * 2 ^ 455))⟩
def q11EdgeS001G021082F04AtanShifted : QI := ⟨((13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Rat) / (9009 * 2 ^ 455)), ((13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Rat) / (9009 * 2 ^ 455))⟩
def q11EdgeS001G021082F04AtanPositive : QI := ⟨((124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601 : Rat) / (859165191650390625 * 2 ^ 455)), ((124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS001G021082F04AtanValue : QI := ⟨((1709924739525 : Rat) / 1099511627776), ((1709924739527 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_379e168fbe8d6c11 : q11EdgeS001G021082F04AtanSeries.lo = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_842d3070dd1ffd42 : q11EdgeS001G021082F04AtanSeries.hi = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanSeries_exact : atser q11EdgeS001G021082F04AtanRatio = q11EdgeS001G021082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082F04AtanRatio q11EdgeS001G021082F04AtanDown q11EdgeS001G021082F04AtanUp q11EdgeS001G021082F04AtanH0 q11EdgeS001G021082F04AtanP6 q11EdgeS001G021082F04AtanSeries
    q11EdgeS001G021082F04AtanDown_exact q11EdgeS001G021082F04AtanUp_exact q11EdgeS001G021082F04AtanH0_exact q11EdgeS001G021082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04AtanDown = N3.frac (537046435) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G021082F04AtanUp = N3.frac (17185485921) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082F04AtanH0 = N3.frac (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_fdf7735a7f52d301
  have hBridge7 : q11EdgeS001G021082F04AtanP6 = N3.frac (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_80666eac88e83f16
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (537046435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 537046435 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (537046435 : Int) * (1589265130001454446799524121736328483257343908061647549143264734148512291967516984862103089888772205528412457 : Int) * (((693 * 2 ^ 385 : Nat) : Int) : Int) = (853509172337092655468581589275001221922313733393475576493877629735681286954834132522141431027249659506121201241440795 : Int) * 34359738368 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanH0) = N3.frac (853509172337092655468581589275001221922313733393475576493877629735681286954834132522141431027249659506121201241440795) (((693 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (537046435 : Int) * (575628192451444109970311656378646810710546931254695570469730465753356889634575187096205660559883056640625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) = N3.frac (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) / (13 : Rat)) = N3.frac (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((853509172337092655468581589275001221922313733393475576493877629735681286954834132522141431027249659506121201241440795 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanH0) - ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) / (13 : Rat))) = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((853509172337092655468581589275001221922313733393475576493877629735681286954834132522141431027249659506121201241440795 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (309139068641541969861303830897097279816219046330524333131060022043729906860937056969475252030505299585750732421875 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (13099395101866118916266034123381938956520768979453317374566040806297186266129062308862074794653620668418733277265284771272260044898366526415 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanH0) + ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) / (13 : Rat))) = N3.frac (13099395101866118916266034123381938956520768979453317374566040806297186266129062308862074794653620668418733277265284771272260044898366526415) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17185485921 : Int) * 34359738368 - (537046435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G021082F04AtanUp - q11EdgeS001G021082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((13099395101866118916266034123381938956520768979453317374566040806297186266129062308862074794653620668418733277265284771272260044898366526415 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 455 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanH0) + ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G021082F04AtanUp - q11EdgeS001G021082F04AtanDown)) = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082F04AtanSeries.lo = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_379e168fbe8d6c11
  have hBridge52 : q11EdgeS001G021082F04AtanSeries.hi = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_842d3070dd1ffd42
  have hInt53 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanH0) - ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) / (13 : Rat))) = q11EdgeS001G021082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanH0) + ((q11EdgeS001G021082F04AtanDown * q11EdgeS001G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G021082F04AtanUp - q11EdgeS001G021082F04AtanDown)) = q11EdgeS001G021082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d9f82541bc33ffef : q11EdgeS001G021082F04AtanShifted.lo = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f58d04f8c975a48e : q11EdgeS001G021082F04AtanShifted.hi = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanShifted_exact : atanS q11EdgeS001G021082F04AtanReduced = q11EdgeS001G021082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082F04AtanReduced q11EdgeS001G021082F04AtanRatio q11EdgeS001G021082F04AtanIndex q11EdgeS001G021082F04AtanSeries q11EdgeS001G021082F04AtanShifted
    q11EdgeS001G021082F04AtanIndex_exact q11EdgeS001G021082F04AtanRatio_exact q11EdgeS001G021082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04AtanSeries.lo = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_379e168fbe8d6c11
  have hBridge5 : q11EdgeS001G021082F04AtanSeries.hi = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_842d3070dd1ffd42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) + (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * 1) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * 1 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082F04AtanSeries.lo) = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) + (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * 1) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * 1 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082F04AtanSeries.hi) = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082F04AtanShifted.lo = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d9f82541bc33ffef
  have hBridge17 : q11EdgeS001G021082F04AtanShifted.hi = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f58d04f8c975a48e
  have hInt18 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082F04AtanSeries.lo) = q11EdgeS001G021082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082F04AtanSeries.hi) = q11EdgeS001G021082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d9bdfc747d44bca0 : q11EdgeS001G021082F04AtanPositive.lo = N3.frac (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca9b1d830156ce6f : q11EdgeS001G021082F04AtanPositive.hi = N3.frac (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F04AtanPositive_exact : atanP q11EdgeS001G021082F04AtanMagnitude = q11EdgeS001G021082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082F04AtanMagnitude q11EdgeS001G021082F04AtanReduced q11EdgeS001G021082F04AtanShifted q11EdgeS001G021082F04AtanPositive
    q11EdgeS001G021082F04AtanReduced_exact q11EdgeS001G021082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04AtanMagnitude = N3.frac (55328741446772184941) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (55328741446772184941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54463947220772184940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082F04AtanShifted.lo = N3.frac (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d9f82541bc33ffef
  have hBridge24 : q11EdgeS001G021082F04AtanShifted.hi = N3.frac (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f58d04f8c975a48e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) - (13099395102628416928788446875760537997809374969573521891535667622877717593697333895837809695714629256815711837417854272601339780573635941327 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601 : Int) * 100000000000000000000 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082F04AtanShifted.hi) = N3.frac (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) - (13099395101866118916265605656632801779350541212343693997736215526698972159403342659671522185002711409657773584565970490927034194383229807665 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007 : Int) * 200000000000000000000 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082F04AtanShifted.lo) = N3.frac (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082F04AtanPositive.lo = N3.frac (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d9bdfc747d44bca0
  have hBridge46 : q11EdgeS001G021082F04AtanPositive.hi = N3.frac (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ca9b1d830156ce6f
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082F04AtanShifted.hi) = q11EdgeS001G021082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082F04AtanShifted.lo) = q11EdgeS001G021082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082F04AtanValue_exact : atanI q11EdgeS001G021082F04AtanArgument = q11EdgeS001G021082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082F04AtanArgument q11EdgeS001G021082F04AtanMagnitude q11EdgeS001G021082F04AtanPositive q11EdgeS001G021082F04AtanValue
    q11EdgeS001G021082F04AtanMagnitude_exact q11EdgeS001G021082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04AtanArgument = N3.frac (55328741446772184941) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (55328741446772184941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55328741446772184941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082F04AtanPositive.lo = N3.frac (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d9bdfc747d44bca0
  have hBridge10 : q11EdgeS001G021082F04AtanPositive.hi = N3.frac (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ca9b1d830156ce6f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709924739525 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61896178681847055414382067964469759115271343366637199362450494283913812164187526471196254793250087442272922031445697326399990237753003811634255310803173376 rfl
  have hInt13 : (124308798837986192874378202992212159235148732315863861723873287200348626589637048003331327123683930722436745509173191547084974392151114877368207711526005601 : Int) * 1099511627776 < ((1709924739525 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18036561396023092009432118867354372354357013791957141519824227449708982594279293490298559365444931626781149711118413965143139963323527388365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS001G021082F04AtanPositive.lo) = N3.frac (1709924739525) 1099511627776 := root129_rdn_cert (1709924739525 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709924739527 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61896179121326869187450988378889781777849063322550797026522019458975149245916034465228507354450758304507401116968264320512744388770047763114070347121426431 rfl
  have hInt17 : (124308798838058891278376923052763075392271583019656259119750582056227004162034527648773722361849273344960545173233333415432326200962965559793139854230607007 : Int) * 1099511627776 ≤ (1709924739527 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18036560956543278236363198452934349691779293836043543855752702274647645512550785496266306804244260764546670625595846971030385812306483436885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS001G021082F04AtanPositive.hi) = N3.frac (1709924739527) 1099511627776 := root129_rup_cert (1709924739527 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082F04AtanValue.lo = N3.frac (1709924739525) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082F04AtanValue.hi = N3.frac (1709924739527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709924739525 : Int) * 1099511627776 = (1709924739525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082F04AtanPositive.lo) = q11EdgeS001G021082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709924739527 : Int) * 1099511627776 = (1709924739527 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082F04AtanPositive.hi) = q11EdgeS001G021082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082F04 : EV := ⟨⟨((3626993012069 : Rat) / 549755813888), ((3626993012185 : Rat) / 549755813888)⟩, ⟨((1061989296999 : Rat) / 549755813888), ((4247957188063 : Rat) / 2199023255552)⟩, ⟨((1709924739525 : Rat) / 1099511627776), ((1709924739527 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082F04AtU_exact : edge q11EdgeS001G021082F04U q11EdgeS001G021082Y = q11EdgeS001G021082F04 := by
  refine q11Edge082_exact q11EdgeS001G021082F04U q11EdgeS001G021082Y q11EdgeS001G021082F04LogArgument q11EdgeS001G021082F04AtanArgument q11EdgeS001G021082F04LogValue q11EdgeS001G021082F04AtanValue q11EdgeS001G021082F04
    q11EdgeS001G021082F04LogArgument_exact q11EdgeS001G021082F04AtanArgument_exact q11EdgeS001G021082F04LogValue_exact q11EdgeS001G021082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F04U = N3.frac (55328741446772184941) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (55328741446772184941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55328741446772184941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082F04LogValue.lo = N3.frac (1061989296999) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G021082F04LogValue.hi = N3.frac (4247957188063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061989296999 : Int) * (549755813888 : Int) = (1061989296999 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) = N3.frac (1061989296999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247957188063 : Int) * (2199023255552 : Int) = (4247957188063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) = N3.frac (4247957188063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082F04AtanValue.lo = N3.frac (1709924739525) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082F04AtanValue.hi = N3.frac (1709924739527) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061989296999 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512233483111 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) - (1 : Rat)) = N3.frac (512233483111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55328741446772184941 : Int) * (512233483111 : Int) * (4407846699889759244737576960000 : Int) = (28341233947428065700440292031451 : Int) * 8017826439554045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) - (1 : Rat))) = N3.frac (28341233947428065700440292031451) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1709924739525 : Int) * (13774520937155497639804928 : Int) = (2310520377555896847890625 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.lo) = N3.frac (2310520377555896847890625) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((28341233947428065700440292031451 : Int) * 13774520937155497639804928 + (2310520377555896847890625 : Int) * 4407846699889759244737576960000) * (4407846699889759244737576960000 : Int) = (29080600468245952691765292031451 : Int) * 4407846699889759244737576960000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.lo)) = N3.frac (29080600468245952691765292031451) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247957188063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048933932511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048933932511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55328741446772184941 : Int) * (2048933932511 : Int) * (17631386799559036978950307840000 : Int) = (113364935793419288478694904516851 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) - (1 : Rat))) = N3.frac (113364935793419288478694904516851) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1709924739527 : Int) * (13774520937155497639804928 : Int) = (2310520377558599329846875 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.hi) = N3.frac (2310520377558599329846875) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (97410976793143850712432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((113364935793419288478694904516851 : Int) * 13774520937155497639804928 + (2310520377558599329846875 : Int) * 17631386799559036978950307840000) * (97410976793143850712432640000 : Int) = (642665203738642517242535384071 : Int) * 17631386799559036978950307840000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.hi)) = N3.frac (642665203738642517242535384071) (97410976793143850712432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4407846699889759244737576960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7253986024138 : Int) * 4407846699889759244737576960000 ≤ (29080600468245952691765292031451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1496497010779441202498136702976 rfl
  have hInt80 : (29080600468245952691765292031451 : Int) * 1099511627776 < ((7253986024138 : Int)+1) * 4407846699889759244737576960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2911349689110318042239440257023 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.lo))) = N3.frac (7253986024138) 1099511627776 := root129_rdn_cert (7253986024138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (97410976793143850712432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7253986024370 : Int)-1) * 97410976793143850712432640000 < (642665203738642517242535384071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71032479703332610871547396095 rfl
  have hInt84 : (642665203738642517242535384071 : Int) * 1099511627776 ≤ (7253986024370 : Int) * 97410976793143850712432640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26378497089811239840885243904 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.hi))) = N3.frac (7253986024370) 1099511627776 := root129_rup_cert (7253986024370 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082F04.g.lo = N3.frac (3626993012069) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7253986024138 : Int) * 549755813888 = (3626993012069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.lo))) = q11EdgeS001G021082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082F04.g.hi = N3.frac (3626993012185) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7253986024370 : Int) * 549755813888 = (3626993012185 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F04AtanValue.hi))) = q11EdgeS001G021082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082F04.l.lo = N3.frac (1061989296999) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061989296999 : Int) * 549755813888 = (1061989296999 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.lo) = q11EdgeS001G021082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082F04.l.hi = N3.frac (4247957188063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247957188063 : Int) * 2199023255552 = (4247957188063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F04LogValue.hi) = q11EdgeS001G021082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082F04.a.lo = N3.frac (1709924739525) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709924739525 : Int) * 1099511627776 = (1709924739525 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082F04AtanValue.lo = q11EdgeS001G021082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082F04.a.hi = N3.frac (1709924739527) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709924739527 : Int) * 1099511627776 = (1709924739527 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082F04AtanValue.hi = q11EdgeS001G021082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082F04_exact : edge (q11EdgeS001G021082X + frequencyEdge 4) q11EdgeS001G021082Y = q11EdgeS001G021082F04 := by
  rw [q11EdgeS001G021082F04U_exact]
  exact q11EdgeS001G021082F04AtU_exact

end Li2Lean.P0.Q11Data
end
