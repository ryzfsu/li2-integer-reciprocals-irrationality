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
def q11EdgeS001G021082F02U : Rat := ((39293088567664094941 : Rat) / 8017826439554045000)
def q11EdgeS001G021082F02LogArgument : Rat := ((1544694678239617735232660301184661793481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082F02AtanArgument : Rat := ((39293088567664094941 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082F02U_exact : q11EdgeS001G021082X + frequencyEdge 2 = q11EdgeS001G021082F02U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 2 + (5 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (39293088567664094941 : Int) * 8017826439554045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G021082X + frequencyEdge 2) = N3.frac (39293088567664094941) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082F02U = N3.frac (39293088567664094941) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39293088567664094941 : Int) * 8017826439554045000 = (39293088567664094941 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X + frequencyEdge 2) = q11EdgeS001G021082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082F02LogArgument_exact : q11EdgeS001G021082F02U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082F02LogArgument := by
  have hBridge1 : q11EdgeS001G021082F02U = N3.frac (39293088567664094941) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39293088567664094941 : Int) * (39293088567664094941 : Int) * (64285540814811894020098475862025000000 : Int) = (1543946809186294796156660301184661793481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082F02U * q11EdgeS001G021082F02U) = N3.frac (1543946809186294796156660301184661793481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02U ^ 2) = (q11EdgeS001G021082F02U * q11EdgeS001G021082F02U) := pow_two q11EdgeS001G021082F02U
  have hBridge8 : (q11EdgeS001G021082F02U ^ 2) = N3.frac (1543946809186294796156660301184661793481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1543946809186294796156660301184661793481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (1544694678239617735232660301184661793481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082F02U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (1544694678239617735232660301184661793481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082F02LogArgument = N3.frac (1544694678239617735232660301184661793481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1544694678239617735232660301184661793481 : Int) * 64285540814811894020098475862025000000 = (1544694678239617735232660301184661793481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082F02U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082F02AtanArgument_exact : q11EdgeS001G021082F02U / q11EdgeS001G021082Y = q11EdgeS001G021082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G021082F02U = N3.frac (39293088567664094941) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39293088567664094941 : Int) * 1603565287910809 * (864794226000000000 : Int) = (39293088567664094941 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082F02U / q11EdgeS001G021082Y) = N3.frac (39293088567664094941) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082F02AtanArgument = N3.frac (39293088567664094941) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39293088567664094941 : Int) * 864794226000000000 = (39293088567664094941 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082F02U / q11EdgeS001G021082Y) = q11EdgeS001G021082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082F02LogK : Int := 5
def q11EdgeS001G021082F02LogDown : Rat := ((206404520869 : Rat) / 274877906944)
def q11EdgeS001G021082F02LogUp : Rat := ((825618083477 : Rat) / 1099511627776)
def q11EdgeS001G021082F02LogY : Rat := ((-68473386075 : Rat) / 481282427813)
theorem q11EdgeS001G021082F02LogK_exact : logRed q11EdgeS001G021082F02LogArgument = q11EdgeS001G021082F02LogK := by
  have hBridge1 : q11EdgeS001G021082F02LogArgument = N3.frac (1544694678239617735232660301184661793481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18813329144640615803119316144196884921 : Int) * 1544694678239617735232660301184661793481 + (-452058877336236247289957649879399038689 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082F02LogArgument.num = (1544694678239617735232660301184661793481 : Int) ∧ q11EdgeS001G021082F02LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (18813329144640615803119316144196884921) (-452058877336236247289957649879399038689) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1544694678239617735232660301184661793481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1544694678239617735232660301184661793481 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1544694678239617735232660301184661793481 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2057137306073980608643151227584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1544694678239617735232660301184661793481 : Int) * 1 * (2057137306073980608643151227584800000000 : Int) = (1544694678239617735232660301184661793481 : Int) * 64285540814811894020098475862025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082F02LogArgument / pow2z (5 : Int)) = N3.frac (1544694678239617735232660301184661793481) (2057137306073980608643151227584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2057137306073980608643151227584800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057137306073980608643151227584799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1544694678239617735232660301184661793481 : Int) * 3 ≤ (4 : Int) * 2057137306073980608643151227584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3594465189577069228874624006785214619557 rfl
  have hBridge42 : (q11EdgeS001G021082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2057137306073980608643151227584800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057137306073980608643151227584799999999 rfl
  have hInt45 : (2 : Int) * 2057137306073980608643151227584800000000 ≤ (1544694678239617735232660301184661793481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519809422570891988411678448384385380443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G021082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1544694678239617735232660301184661793481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G021082F02LogDown_exact : rdn (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK) = q11EdgeS001G021082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogArgument = N3.frac (1544694678239617735232660301184661793481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2057137306073980608643151227584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1544694678239617735232660301184661793481 : Int) * 1 * (2057137306073980608643151227584800000000 : Int) = (1544694678239617735232660301184661793481 : Int) * 64285540814811894020098475862025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK) = N3.frac (1544694678239617735232660301184661793481) (2057137306073980608643151227584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2057137306073980608643151227584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825618083476 : Int) * 2057137306073980608643151227584800000000 ≤ (1544694678239617735232660301184661793481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385178259314396522602629445565055328256 rfl
  have hInt18 : (1544694678239617735232660301184661793481 : Int) * 1099511627776 < ((825618083476 : Int)+1) * 2057137306073980608643151227584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1671959046759584086040521782019744671743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK)) = N3.frac (825618083476) 1099511627776 := root129_rdn_cert (825618083476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082F02LogDown = N3.frac (206404520869) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825618083476 : Int) * 274877906944 = (206404520869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK)) = q11EdgeS001G021082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082F02LogUp_exact : rup (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK) = q11EdgeS001G021082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogArgument = N3.frac (1544694678239617735232660301184661793481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2057137306073980608643151227584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1544694678239617735232660301184661793481 : Int) * 1 * (2057137306073980608643151227584800000000 : Int) = (1544694678239617735232660301184661793481 : Int) * 64285540814811894020098475862025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK) = N3.frac (1544694678239617735232660301184661793481) (2057137306073980608643151227584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2057137306073980608643151227584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825618083477 : Int)-1) * 2057137306073980608643151227584800000000 < (1544694678239617735232660301184661793481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385178259314396522602629445565055328255 rfl
  have hInt18 : (1544694678239617735232660301184661793481 : Int) * 1099511627776 ≤ (825618083477 : Int) * 2057137306073980608643151227584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671959046759584086040521782019744671744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK)) = N3.frac (825618083477) 1099511627776 := root129_rup_cert (825618083477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082F02LogUp = N3.frac (825618083477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825618083477 : Int) * 1099511627776 = (825618083477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082F02LogArgument / pow2z q11EdgeS001G021082F02LogK)) = q11EdgeS001G021082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082F02LogY_exact : logCoordinate q11EdgeS001G021082F02LogDown = q11EdgeS001G021082F02LogY := by
  have hBridge1 : q11EdgeS001G021082F02LogDown = N3.frac (206404520869) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206404520869 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68473386075 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082F02LogDown - (1 : Rat)) = N3.frac (-68473386075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206404520869 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481282427813 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082F02LogDown + (1 : Rat)) = N3.frac (481282427813) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68473386075 : Int) * 274877906944 * (481282427813 : Int) = (-68473386075 : Int) * 274877906944 * (481282427813 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082F02LogDown - (1 : Rat)) / (q11EdgeS001G021082F02LogDown + (1 : Rat))) = N3.frac (-68473386075) (481282427813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082F02LogDown = ((q11EdgeS001G021082F02LogDown - (1 : Rat)) / (q11EdgeS001G021082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082F02LogDown = N3.frac (-68473386075) (481282427813) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt23 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68473386075 : Int) * 481282427813 = (-68473386075 : Int) * 481282427813 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082F02LogDown = q11EdgeS001G021082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082F02LogH0 : Rat := ((51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748 : Rat) / 51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373)
def q11EdgeS001G021082F02LogH1 : Rat := ((224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117 : Rat) / 664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351)
def q11EdgeS001G021082F02LogH2 : Rat := ((971010624968589477275257782094377120346585839353897044799078859407535968 : Rat) / 4784766642641754008607655607413127641562483033456302542680696716855195465)
def q11EdgeS001G021082F02LogH3 : Rat := ((599636678192556916006612729280989997839688912071 : Rat) / 4131338180444513646542661774034880752313245711997)
def q11EdgeS001G021082F02LogH4 : Rat := ((2590157969942515150743284 : Rat) / 22931644756835980040333931)
def q11EdgeS001G021082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082F02LogP1 : Rat := ((4688604600576003905625 : Rat) / 231632775321575555962969)
def q11EdgeS001G021082F02LogP2 : Rat := ((21983013100542469123394462249295253906640625 : Rat) / 53653742603175501903151451610842607172899294961)
def q11EdgeS001G021082F02LogP3 : Rat := ((103069656357725984630623246337828254537933893575876039123291015625 : Rat) / 12427965305562997424954949629644487380681774112873513097871939524299209)
def q11EdgeS001G021082F02LogP4 : Rat := ((483252864978621821692146232937262421105033280710089398481009918813917800903472900390625 : Rat) / 2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521)
def q11EdgeS001G021082F02LogP5 : Rat := ((2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625 : Rat) / 666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849)
def q11EdgeS001G021082F02LogP6 : Rat := ((10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625 : Rat) / 154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681)
theorem q11EdgeS001G021082F02LogH6_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 6 0 = q11EdgeS001G021082F02LogH6 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082F02LogH5_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 5 1 = q11EdgeS001G021082F02LogH5 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4688604600576003905625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231632775321575555962969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH6)) = q11EdgeS001G021082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 5 0 q11EdgeS001G021082F02LogH6 q11EdgeS001G021082F02LogH5 q11EdgeS001G021082F02LogH6_exact hBridge32
theorem q11EdgeS001G021082F02LogH4_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 4 2 = q11EdgeS001G021082F02LogH4 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH4 = N3.frac (2590157969942515150743284) (22931644756835980040333931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2547960528537331115592659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4688604600576003905625 : Int) * (1 : Int) * (2547960528537331115592659 : Int) = (4688604600576003905625 : Int) * 231632775321575555962969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH5) = N3.frac (4688604600576003905625) (2547960528537331115592659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2547960528537331115592659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22931644756835980040333931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2547960528537331115592659 + (4688604600576003905625 : Int) * 9) * (22931644756835980040333931 : Int) = (2590157969942515150743284 : Int) * 9 * 2547960528537331115592659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH5)) = N3.frac (2590157969942515150743284) (22931644756835980040333931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22931644756835980040333931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22931644756835980040333931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2590157969942515150743284 : Int) * 22931644756835980040333931 = (2590157969942515150743284 : Int) * 22931644756835980040333931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH5)) = q11EdgeS001G021082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 4 1 q11EdgeS001G021082F02LogH5 q11EdgeS001G021082F02LogH4 q11EdgeS001G021082F02LogH5_exact hBridge32
theorem q11EdgeS001G021082F02LogH3_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 3 3 = q11EdgeS001G021082F02LogH3 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH3 = N3.frac (599636678192556916006612729280989997839688912071) (4131338180444513646542661774034880752313245711997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F02LogH4 = N3.frac (2590157969942515150743284) (22931644756835980040333931) := rfl
  have hInt19 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22931644756835980040333931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (590191168634930520934665967719268678901892244571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4688604600576003905625 : Int) * (2590157969942515150743284 : Int) * (590191168634930520934665967719268678901892244571 : Int) = (1349358508232342153135251651674474133970952500 : Int) * 231632775321575555962969 * 22931644756835980040333931 := rfl
  have hBridge23 : ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH4) = N3.frac (1349358508232342153135251651674474133970952500) (590191168634930520934665967719268678901892244571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (590191168634930520934665967719268678901892244571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4131338180444513646542661774034880752313245711997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 590191168634930520934665967719268678901892244571 + (1349358508232342153135251651674474133970952500 : Int) * 7) * (4131338180444513646542661774034880752313245711997 : Int) = (599636678192556916006612729280989997839688912071 : Int) * 7 * 590191168634930520934665967719268678901892244571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH4)) = N3.frac (599636678192556916006612729280989997839688912071) (4131338180444513646542661774034880752313245711997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4131338180444513646542661774034880752313245711997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4131338180444513646542661774034880752313245711997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (599636678192556916006612729280989997839688912071 : Int) * 4131338180444513646542661774034880752313245711997 = (599636678192556916006612729280989997839688912071 : Int) * 4131338180444513646542661774034880752313245711997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH4)) = q11EdgeS001G021082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 3 2 q11EdgeS001G021082F02LogH4 q11EdgeS001G021082F02LogH3 q11EdgeS001G021082F02LogH4_exact hBridge32
theorem q11EdgeS001G021082F02LogH2_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 2 4 = q11EdgeS001G021082F02LogH2 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH2 = N3.frac (971010624968589477275257782094377120346585839353897044799078859407535968) (4784766642641754008607655607413127641562483033456302542680696716855195465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F02LogH3 = N3.frac (599636678192556916006612729280989997839688912071) (4131338180444513646542661774034880752313245711997) := rfl
  have hInt19 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4131338180444513646542661774034880752313245711997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (956953328528350801721531121482625528312496606691260508536139343371039093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4688604600576003905625 : Int) * (599636678192556916006612729280989997839688912071 : Int) * (956953328528350801721531121482625528312496606691260508536139343371039093 : Int) = (2811459288047735110745332122350318406817846532527307252587903207299375 : Int) * 231632775321575555962969 * 4131338180444513646542661774034880752313245711997 := rfl
  have hBridge23 : ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH3) = N3.frac (2811459288047735110745332122350318406817846532527307252587903207299375) (956953328528350801721531121482625528312496606691260508536139343371039093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (956953328528350801721531121482625528312496606691260508536139343371039093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4784766642641754008607655607413127641562483033456302542680696716855195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 956953328528350801721531121482625528312496606691260508536139343371039093 + (2811459288047735110745332122350318406817846532527307252587903207299375 : Int) * 5) * (4784766642641754008607655607413127641562483033456302542680696716855195465 : Int) = (971010624968589477275257782094377120346585839353897044799078859407535968 : Int) * 5 * 956953328528350801721531121482625528312496606691260508536139343371039093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH3)) = N3.frac (971010624968589477275257782094377120346585839353897044799078859407535968) (4784766642641754008607655607413127641562483033456302542680696716855195465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4784766642641754008607655607413127641562483033456302542680696716855195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4784766642641754008607655607413127641562483033456302542680696716855195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (971010624968589477275257782094377120346585839353897044799078859407535968 : Int) * 4784766642641754008607655607413127641562483033456302542680696716855195465 = (971010624968589477275257782094377120346585839353897044799078859407535968 : Int) * 4784766642641754008607655607413127641562483033456302542680696716855195465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH3)) = q11EdgeS001G021082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 2 3 q11EdgeS001G021082F02LogH3 q11EdgeS001G021082F02LogH2 q11EdgeS001G021082F02LogH3_exact hBridge32
theorem q11EdgeS001G021082F02LogH1_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 1 5 = q11EdgeS001G021082F02LogH1 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH1 = N3.frac (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117) (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F02LogH2 = N3.frac (971010624968589477275257782094377120346585839353897044799078859407535968) (4784766642641754008607655607413127641562483033456302542680696716855195465) := rfl
  have hInt19 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4784766642641754008607655607413127641562483033456302542680696716855195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221661755340241361028351163035796434432393485833241971946052500422679327291488109604837759347117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4688604600576003905625 : Int) * (971010624968589477275257782094377120346585839353897044799078859407535968 : Int) * (221661755340241361028351163035796434432393485833241971946052500422679327291488109604837759347117 : Int) = (910536976687181878209929757034263973251358474872163361854706148069868286130272758225133004000 : Int) * 231632775321575555962969 * 4784766642641754008607655607413127641562483033456302542680696716855195465 := rfl
  have hBridge23 : ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH2) = N3.frac (910536976687181878209929757034263973251358474872163361854706148069868286130272758225133004000) (221661755340241361028351163035796434432393485833241971946052500422679327291488109604837759347117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221661755340241361028351163035796434432393485833241971946052500422679327291488109604837759347117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221661755340241361028351163035796434432393485833241971946052500422679327291488109604837759347117 + (910536976687181878209929757034263973251358474872163361854706148069868286130272758225133004000 : Int) * 3) * (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 : Int) = (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117 : Int) * 3 * 221661755340241361028351163035796434432393485833241971946052500422679327291488109604837759347117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH2)) = N3.frac (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117) (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117 : Int) * 664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 = (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117 : Int) * 664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH2)) = q11EdgeS001G021082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 1 4 q11EdgeS001G021082F02LogH2 q11EdgeS001G021082F02LogH1 q11EdgeS001G021082F02LogH2_exact hBridge32
theorem q11EdgeS001G021082F02LogH0_exact : hsum (q11EdgeS001G021082F02LogY ^ 2) 0 6 = q11EdgeS001G021082F02LogH0 := by
  have hBridge1 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt2 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge6 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge8 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F02LogH0 = N3.frac (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748) (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F02LogH1 = N3.frac (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117) (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351) := rfl
  have hInt19 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4688604600576003905625 : Int) * (224393366270302906662980952306899226352147561257858462031616618866888932149878927879513158359117 : Int) * (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) = (350697256477892835647152918796058396181625361201501629373736145503136393222331772536789843457523898925543502775444375 : Int) * 231632775321575555962969 * 664985266020724083085053489107389303297180457499725915838157501268037981874464328814513278041351 := rfl
  have hBridge23 : ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH1) = N3.frac (350697256477892835647152918796058396181625361201501629373736145503136393222331772536789843457523898925543502775444375) (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 + (350697256477892835647152918796058396181625361201501629373736145503136393222331772536789843457523898925543502775444375 : Int) * 1) * (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) = (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748 : Int) * 1 * 51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH1)) = N3.frac (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748) (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748 : Int) * 51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 = (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748 : Int) * 51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082F02LogY ^ 2) * q11EdgeS001G021082F02LogH1)) = q11EdgeS001G021082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 0 5 q11EdgeS001G021082F02LogH1 q11EdgeS001G021082F02LogH0 q11EdgeS001G021082F02LogH1_exact hBridge32
theorem q11EdgeS001G021082F02LogP0_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082F02LogP0 := by
  have hBridge1 : q11EdgeS001G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082F02LogP1_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082F02LogP1 := by
  have hBridge1 : q11EdgeS001G021082F02LogP1 = N3.frac (4688604600576003905625) (231632775321575555962969) := rfl
  have hBridge2 : q11EdgeS001G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt4 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge8 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge10 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4688604600576003905625 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 1 * 231632775321575555962969 := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogP0 * (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4688604600576003905625 : Int) * 231632775321575555962969 = (4688604600576003905625 : Int) * 231632775321575555962969 := rfl
  have hBridge19 : (q11EdgeS001G021082F02LogP0 * (q11EdgeS001G021082F02LogY ^ 2)) = q11EdgeS001G021082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 0 q11EdgeS001G021082F02LogP0 q11EdgeS001G021082F02LogP1 q11EdgeS001G021082F02LogP0_exact hBridge19
theorem q11EdgeS001G021082F02LogP2_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082F02LogP2 := by
  have hBridge1 : q11EdgeS001G021082F02LogP2 = N3.frac (21983013100542469123394462249295253906640625) (53653742603175501903151451610842607172899294961) := rfl
  have hBridge2 : q11EdgeS001G021082F02LogP1 = N3.frac (4688604600576003905625) (231632775321575555962969) := rfl
  have hBridge3 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt4 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge8 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge10 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge9.trans hBridge8
  have hInt11 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53653742603175501903151451610842607172899294961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4688604600576003905625 : Int) * (4688604600576003905625 : Int) * (53653742603175501903151451610842607172899294961 : Int) = (21983013100542469123394462249295253906640625 : Int) * 231632775321575555962969 * 231632775321575555962969 := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogP1 * (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (21983013100542469123394462249295253906640625) (53653742603175501903151451610842607172899294961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53653742603175501903151451610842607172899294961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53653742603175501903151451610842607172899294961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21983013100542469123394462249295253906640625 : Int) * 53653742603175501903151451610842607172899294961 = (21983013100542469123394462249295253906640625 : Int) * 53653742603175501903151451610842607172899294961 := rfl
  have hBridge19 : (q11EdgeS001G021082F02LogP1 * (q11EdgeS001G021082F02LogY ^ 2)) = q11EdgeS001G021082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 1 q11EdgeS001G021082F02LogP1 q11EdgeS001G021082F02LogP2 q11EdgeS001G021082F02LogP1_exact hBridge19
theorem q11EdgeS001G021082F02LogP3_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082F02LogP3 := by
  have hBridge1 : q11EdgeS001G021082F02LogP3 = N3.frac (103069656357725984630623246337828254537933893575876039123291015625) (12427965305562997424954949629644487380681774112873513097871939524299209) := rfl
  have hBridge2 : q11EdgeS001G021082F02LogP2 = N3.frac (21983013100542469123394462249295253906640625) (53653742603175501903151451610842607172899294961) := rfl
  have hBridge3 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt4 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge8 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge10 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge9.trans hBridge8
  have hInt11 : (53653742603175501903151451610842607172899294961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12427965305562997424954949629644487380681774112873513097871939524299209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21983013100542469123394462249295253906640625 : Int) * (4688604600576003905625 : Int) * (12427965305562997424954949629644487380681774112873513097871939524299209 : Int) = (103069656357725984630623246337828254537933893575876039123291015625 : Int) * 53653742603175501903151451610842607172899294961 * 231632775321575555962969 := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogP2 * (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (103069656357725984630623246337828254537933893575876039123291015625) (12427965305562997424954949629644487380681774112873513097871939524299209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12427965305562997424954949629644487380681774112873513097871939524299209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12427965305562997424954949629644487380681774112873513097871939524299209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103069656357725984630623246337828254537933893575876039123291015625 : Int) * 12427965305562997424954949629644487380681774112873513097871939524299209 = (103069656357725984630623246337828254537933893575876039123291015625 : Int) * 12427965305562997424954949629644487380681774112873513097871939524299209 := rfl
  have hBridge19 : (q11EdgeS001G021082F02LogP2 * (q11EdgeS001G021082F02LogY ^ 2)) = q11EdgeS001G021082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 2 q11EdgeS001G021082F02LogP2 q11EdgeS001G021082F02LogP3 q11EdgeS001G021082F02LogP2_exact hBridge19
theorem q11EdgeS001G021082F02LogP4_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082F02LogP4 := by
  have hBridge1 : q11EdgeS001G021082F02LogP4 = N3.frac (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625) (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521) := rfl
  have hBridge2 : q11EdgeS001G021082F02LogP3 = N3.frac (103069656357725984630623246337828254537933893575876039123291015625) (12427965305562997424954949629644487380681774112873513097871939524299209) := rfl
  have hBridge3 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt4 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge8 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge10 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge9.trans hBridge8
  have hInt11 : (12427965305562997424954949629644487380681774112873513097871939524299209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103069656357725984630623246337828254537933893575876039123291015625 : Int) * (4688604600576003905625 : Int) * (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 : Int) = (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625 : Int) * 12427965305562997424954949629644487380681774112873513097871939524299209 * 231632775321575555962969 := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogP3 * (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625) (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625 : Int) * 2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 = (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625 : Int) * 2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 := rfl
  have hBridge19 : (q11EdgeS001G021082F02LogP3 * (q11EdgeS001G021082F02LogY ^ 2)) = q11EdgeS001G021082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 3 q11EdgeS001G021082F02LogP3 q11EdgeS001G021082F02LogP4 q11EdgeS001G021082F02LogP3_exact hBridge19
theorem q11EdgeS001G021082F02LogP5_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082F02LogP5 := by
  have hBridge1 : q11EdgeS001G021082F02LogP5 = N3.frac (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625) (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849) := rfl
  have hBridge2 : q11EdgeS001G021082F02LogP4 = N3.frac (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625) (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521) := rfl
  have hBridge3 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt4 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge8 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge10 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge9.trans hBridge8
  have hInt11 : (2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483252864978621821692146232937262421105033280710089398481009918813917800903472900390625 : Int) * (4688604600576003905625 : Int) * (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 : Int) = (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625 : Int) * 2878724095327809883485080039425927719901214101730415220078603901593238016772572852010879991521 * 231632775321575555962969 := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogP4 * (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625) (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625 : Int) * 666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 = (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625 : Int) * 666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 := rfl
  have hBridge19 : (q11EdgeS001G021082F02LogP4 * (q11EdgeS001G021082F02LogY ^ 2)) = q11EdgeS001G021082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 4 q11EdgeS001G021082F02LogP4 q11EdgeS001G021082F02LogP5 q11EdgeS001G021082F02LogP4_exact hBridge19
theorem q11EdgeS001G021082F02LogP6_exact : (q11EdgeS001G021082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082F02LogP6 := by
  have hBridge1 : q11EdgeS001G021082F02LogP6 = N3.frac (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625) (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681) := rfl
  have hBridge2 : q11EdgeS001G021082F02LogP5 = N3.frac (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625) (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849) := rfl
  have hBridge3 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hInt4 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge8 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge10 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge9.trans hBridge8
  have hInt11 : (666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2265781605980300712478333563046848675560690293242459018163914584864530200969088017674937716126346588134765625 : Int) * (4688604600576003905625 : Int) * (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 : Int) = (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625 : Int) * 666806851585872439403111194199262748297699576656012039772379716958329050404411613605022706064785006814825963709985849 * 231632775321575555962969 := rfl
  have hBridge15 : (q11EdgeS001G021082F02LogP5 * (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625) (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625 : Int) * 154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 = (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625 : Int) * 154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 := rfl
  have hBridge19 : (q11EdgeS001G021082F02LogP5 * (q11EdgeS001G021082F02LogY ^ 2)) = q11EdgeS001G021082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02LogY ^ 2) 5 q11EdgeS001G021082F02LogP5 q11EdgeS001G021082F02LogP6 q11EdgeS001G021082F02LogP5_exact hBridge19
def q11EdgeS001G021082F02LogPositive : QI := ⟨((3495618840939 : Rat) / 1099511627776), ((1747809420493 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082F02LogPositive_exact : logPos q11EdgeS001G021082F02LogArgument q11EdgeS001G021082F02LogK = q11EdgeS001G021082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082F02LogArgument q11EdgeS001G021082F02LogK q11EdgeS001G021082F02LogDown q11EdgeS001G021082F02LogUp q11EdgeS001G021082F02LogY q11EdgeS001G021082F02LogH0 q11EdgeS001G021082F02LogP6 q11EdgeS001G021082F02LogPositive
    q11EdgeS001G021082F02LogDown_exact q11EdgeS001G021082F02LogUp_exact q11EdgeS001G021082F02LogY_exact q11EdgeS001G021082F02LogH0_exact q11EdgeS001G021082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02LogDown = N3.frac (206404520869) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G021082F02LogUp = N3.frac (825618083477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082F02LogY = N3.frac (-68473386075) (481282427813) := rfl
  have hBridge7 : q11EdgeS001G021082F02LogH0 = N3.frac (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748) (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373) := rfl
  have hBridge8 : q11EdgeS001G021082F02LogP6 = N3.frac (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625) (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206404520869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206404520868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481282427813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481282427812 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68473386075 : Int) * 1 < (0 : Int) * 481282427813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68473386074 rfl
  have hBridge16 : q11EdgeS001G021082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082F02LogY) = N3.frac (68473386075) (481282427813) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68473386075) (481282427813))
  have hInt18 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68473386075 : Int) * (51694824828590070669686714872139290015104492763714428691846974351294473274362026020123538210445969423667142708444354748 : Int) * (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) = (-3539719698567543606876992226738437866380642514476861826864895079576809144529160406995114751078881462274405504967431465314063334100 : Int) * 481282427813 * 51344127572112177834039561953343231618922867402512927062473238205791336881139694247586748366988445524741599205668910373 := rfl
  have hBridge22 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0) = N3.frac (-3539719698567543606876992226738437866380642514476861826864895079576809144529160406995114751078881462274405504967431465314063334100) (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3539719698567543606876992226738437866380642514476861826864895079576809144529160406995114751078881462274405504967431465314063334100 : Int) * (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) = (-7079439397135087213753984453476875732761285028953723653729790159153618289058320813990229502157762924548811009934862930628126668200 : Int) * 1 * 24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) = N3.frac (-7079439397135087213753984453476875732761285028953723653729790159153618289058320813990229502157762924548811009934862930628126668200) (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74336150903317642640662522375703996703526542261972225968247861069983898535521130513184275731029834263096238450887764254304390249764234240326239682665653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68473386075 : Int) * (10623354061699724484247130211235335021244267100043258363503496416144344294423460444764555138618635950490360710024893283843994140625 : Int) * (74336150903317642640662522375703996703526542261972225968247861069983898535521130513184275731029834263096238450887764254304390249764234240326239682665653 : Int) = (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * 481282427813 * 154454321636277567953605876470994481443237961498685185257796261602120656387475034217625969776162055538912263874849712150515676882162558025681 := rfl
  have hBridge32 : ((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) = N3.frac (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875) (74336150903317642640662522375703996703526542261972225968247861069983898535521130513184275731029834263096238450887764254304390249764234240326239682665653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481282427813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68473386075 : Int) * (-68473386075 : Int) * (231632775321575555962969 : Int) = (4688604600576003905625 : Int) * 481282427813 * 481282427813 := rfl
  have hBridge37 : (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) = N3.frac (4688604600576003905625) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082F02LogY ^ 2) = (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogY) := pow_two q11EdgeS001G021082F02LogY
  have hBridge39 : (q11EdgeS001G021082F02LogY ^ 2) = N3.frac (4688604600576003905625) (231632775321575555962969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231632775321575555962969 - (4688604600576003905625 : Int) * 1) * (231632775321575555962969 : Int) = (226944170720999552057344 : Int) * 1 * 231632775321575555962969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2)) = N3.frac (226944170720999552057344) (231632775321575555962969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74336150903317642640662522375703996703526542261972225968247861069983898535521130513184275731029834263096238450887764254304390249764234240326239682665653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231632775321575555962969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72831472566538491265817508865398136664219601087159828899367174582709919001040983819302943795575676084934735638386209888825876681936848046137965205782528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226944170720999552057344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * 231632775321575555962969 * (72831472566538491265817508865398136664219601087159828899367174582709919001040983819302943795575676084934735638386209888825876681936848046137965205782528 : Int) = (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * 74336150903317642640662522375703996703526542261972225968247861069983898535521130513184275731029834263096238450887764254304390249764234240326239682665653 * (226944170720999552057344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))) = N3.frac (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875) (72831472566538491265817508865398136664219601087159828899367174582709919001040983819302943795575676084934735638386209888825876681936848046137965205782528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72831472566538491265817508865398136664219601087159828899367174582709919001040983819302943795575676084934735638386209888825876681936848046137965205782528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * (36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 : Int) = (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * 1 * 72831472566538491265817508865398136664219601087159828899367174582709919001040983819302943795575676084934735638386209888825876681936848046137965205782528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2)))) = N3.frac (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875) (36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G021082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G021082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G021082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825618083477 : Int) * 274877906944 - (206404520869 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G021082F02LogUp - q11EdgeS001G021082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825618083476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206404520869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (825618083476 : Int) = (1 : Int) * 1099511627776 * (206404520869 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082F02LogUp - q11EdgeS001G021082F02LogDown) / q11EdgeS001G021082F02LogDown) = N3.frac (1) (825618083476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7079439397135087213753984453476875732761285028953723653729790159153618289058320813990229502157762924548811009934862930628126668200 : Int) * 36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 - (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * 24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249) * (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) = (-803318751632208800731281176297525092066159116219587768079909338149931349233261987935232102097881738008578123940423940841792277376522766688997087973989775 : Int) * 24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 * 36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) = N3.frac (-803318751632208800731281176297525092066159116219587768079909338149931349233261987935232102097881738008578123940423940841792277376522766688997087973989775) (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-803318751632208800731281176297525092066159116219587768079909338149931349233261987935232102097881738008578123940423940841792277376522766688997087973989775 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328) * (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 : Int) = (850166821239603453767179330306498431781787985158392859363992712090706957542646566782682267019892986952885611665308567397270357475844387968511613406719458640340868074913 : Int) * 2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogK : Rat) * L2.lo)) = N3.frac (850166821239603453767179330306498431781787985158392859363992712090706957542646566782682267019892986952885611665308567397270357475844387968511613406719458640340868074913) (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7079439397135087213753984453476875732761285028953723653729790159153618289058320813990229502157762924548811009934862930628126668200 : Int) * 36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 + (727417024078184605330984002664713397591627028021682679125147599715030549799781076571854596482259001627801054463545640685324370861053466796875 : Int) * 24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249) * (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) = (-803318751520186579023240747076553555655793252990477205764570205564658618877147283266065816305816130150310237689742578454406248710982813576394854087271025 : Int) * 24711026371846542180349364169996055145646384055464898633744110408023122731037879457883060570390512165466531625180525496971739404249 * 36415736283269245632908754432699068332109800543579914449683587291354959500520491909651471897787838042467367819193104944412938340968424023068982602891264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) = N3.frac (-803318751520186579023240747076553555655793252990477205764570205564658618877147283266065816305816130150310237689742578454406248710982813576394854087271025) (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825618083476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-803318751520186579023240747076553555655793252990477205764570205564658618877147283266065816305816130150310237689742578454406248710982813576394854087271025 : Int) * 825618083476 + (1 : Int) * 2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328) * (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) = (-803318751516790321419475165195104433960928381268891166203006122694006265717624962365534555620734595604959378307362773849199845923604005007515366777168497 : Int) * 2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 * 825618083476 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogUp - q11EdgeS001G021082F02LogDown) / q11EdgeS001G021082F02LogDown)) = N3.frac (-803318751516790321419475165195104433960928381268891166203006122694006265717624962365534555620734595604959378307362773849199845923604005007515366777168497) (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-803318751516790321419475165195104433960928381268891166203006122694006265717624962365534555620734595604959378307362773849199845923604005007515366777168497 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328) * (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 : Int) = (850166821250610617704349937832465010997209719530272984713491984309907411356081664160160790835510312906258048409398598509840392271920982043245414529203105152265760338527 : Int) * 2804011693811731913733974091317828261572454641855653412625636221434331881540077877043163336129663529269987322077869080719796252254568649776311660422627328 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogUp - q11EdgeS001G021082F02LogDown) / q11EdgeS001G021082F02LogDown)) + ((q11EdgeS001G021082F02LogK : Rat) * L2.hi)) = N3.frac (850166821250610617704349937832465010997209719530272984713491984309907411356081664160160790835510312906258048409398598509840392271920982043245414529203105152265760338527) (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495618840939 : Int) * 267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 ≤ (850166821239603453767179330306498431781787985158392859363992712090706957542646566782682267019892986952885611665308567397270357475844387968511613406719458640340868074913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216556290570928406316071044204720745280600041013630947986254259603663368129828247064508920992402226435724216344045213469247460769076397997005328355495596544464139583488 rfl
  have hInt115 : (850166821239603453767179330306498431781787985158392859363992712090706957542646566782682267019892986952885611665308567397270357475844387968511613406719458640340868074913 : Int) * 1099511627776 < ((3495618840939 : Int)+1) * 267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50855102958175055305592439540647092775244708614021545741013599038374202970414165220643832468449779453213478403676370919466018487989246245883280617304403455535860416511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogK : Rat) * L2.lo))) = N3.frac (3495618840939) 1099511627776 := root129_rdn_cert (3495618840939 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495618840986 : Int)-1) * 267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 < (850166821250610617704349937832465010997209719530272984713491984309907411356081664160160790835510312906258048409398598509840392271920982043245414529203105152265760338527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18136925987908844417900492840600316266747102712481940792359615717865633159157724938470811094108956810613914425215585023563584428615028893979443873418484364122576125951 rfl
  have hInt119 : (850166821250610617704349937832465010997209719530272984713491984309907411356081664160160790835510312906258048409398598509840392271920982043245414529203105152265760338527 : Int) * 1099511627776 ≤ (3495618840986 : Int) * 267411393529103461621663483745367838055844749627652493727267858642037571100242412285152753460852005888937694747721584388713479257065644242888608972800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249274467541194617203762990904767521789097646915170552934908242924171937941084687346681942366743049078323780322505999365149894828450615348909165099381515635877423874048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogUp - q11EdgeS001G021082F02LogDown) / q11EdgeS001G021082F02LogDown)) + ((q11EdgeS001G021082F02LogK : Rat) * L2.hi))) = N3.frac (3495618840986) 1099511627776 := root129_rup_cert (3495618840986 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082F02LogPositive.lo = N3.frac (3495618840939) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G021082F02LogPositive.hi = N3.frac (1747809420493) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495618840939 : Int) * 1099511627776 = (3495618840939 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogK : Rat) * L2.lo))) = q11EdgeS001G021082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495618840986 : Int) * 549755813888 = (1747809420493 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082F02LogY * q11EdgeS001G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082F02LogY) * q11EdgeS001G021082F02LogP6) / ((1 : Rat) - (q11EdgeS001G021082F02LogY ^ 2))))) + ((q11EdgeS001G021082F02LogUp - q11EdgeS001G021082F02LogDown) / q11EdgeS001G021082F02LogDown)) + ((q11EdgeS001G021082F02LogK : Rat) * L2.hi))) = q11EdgeS001G021082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082F02LogValue : QI := ⟨((3495618840939 : Rat) / 1099511627776), ((1747809420493 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082F02LogValue_exact : logI q11EdgeS001G021082F02LogArgument = q11EdgeS001G021082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082F02LogArgument q11EdgeS001G021082F02LogK q11EdgeS001G021082F02LogPositive q11EdgeS001G021082F02LogValue q11EdgeS001G021082F02LogK_exact q11EdgeS001G021082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02LogArgument = N3.frac (1544694678239617735232660301184661793481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (1544694678239617735232660301184661793481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1544694678239617735232660301184661793480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082F02LogPositive.lo = N3.frac (3495618840939) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G021082F02LogPositive.hi = N3.frac (1747809420493) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G021082F02LogValue.lo = N3.frac (3495618840939) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G021082F02LogValue.hi = N3.frac (1747809420493) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495618840939 : Int) * 1099511627776 = (3495618840939 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G021082F02LogPositive.lo = q11EdgeS001G021082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747809420493 : Int) * 549755813888 = (1747809420493 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G021082F02LogPositive.hi = q11EdgeS001G021082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082F02AtanMagnitude : Rat := ((39293088567664094941 : Rat) / 864794226000000000)
def q11EdgeS001G021082F02AtanReduced : Rat := ((864794226000000000 : Rat) / 39293088567664094941)
def q11EdgeS001G021082F02AtanRatio : Rat := ((864794226000000000 : Rat) / 39293088567664094941)
def q11EdgeS001G021082F02AtanDown : Rat := ((24198945457 : Rat) / 1099511627776)
def q11EdgeS001G021082F02AtanUp : Rat := ((12099472729 : Rat) / 549755813888)
def q11EdgeS001G021082F02AtanIndex : Nat := 0
theorem q11EdgeS001G021082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082F02AtanArgument = q11EdgeS001G021082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082F02AtanArgument = N3.frac (39293088567664094941) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (39293088567664094941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39293088567664094941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082F02AtanMagnitude = N3.frac (39293088567664094941) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39293088567664094941 : Int) * 864794226000000000 = (39293088567664094941 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082F02AtanArgument = q11EdgeS001G021082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082F02AtanMagnitude = q11EdgeS001G021082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G021082F02AtanMagnitude = N3.frac (39293088567664094941) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (39293088567664094941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38428294341664094940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (39293088567664094941 : Int) = (864794226000000000 : Int) * 1 * (39293088567664094941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082F02AtanMagnitude) = N3.frac (864794226000000000) (39293088567664094941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082F02AtanReduced = N3.frac (864794226000000000) (39293088567664094941) := rfl
  have hInt14 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 39293088567664094941 = (864794226000000000 : Int) * 39293088567664094941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082F02AtanMagnitude) = q11EdgeS001G021082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082F02AtanIndex_exact : atIdx q11EdgeS001G021082F02AtanReduced = q11EdgeS001G021082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G021082F02AtanReduced = N3.frac (864794226000000000) (39293088567664094941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (39293088567664094941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39293088567664094940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (864794226000000000 : Int) * 8 < (1 : Int) * 39293088567664094941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32374734759664094940 rfl
  have hBridge13 : q11EdgeS001G021082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082F02AtanIndex]
theorem q11EdgeS001G021082F02AtanRatio_exact : (q11EdgeS001G021082F02AtanReduced - (q11EdgeS001G021082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082F02AtanReduced * ((q11EdgeS001G021082F02AtanIndex : Rat) / 4)) = q11EdgeS001G021082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G021082F02AtanReduced = N3.frac (864794226000000000) (39293088567664094941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 1 - (0 : Int) * 39293088567664094941) * (39293088567664094941 : Int) = (864794226000000000 : Int) * 39293088567664094941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082F02AtanReduced - ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (864794226000000000) (39293088567664094941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 39293088567664094941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082F02AtanReduced * ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082F02AtanReduced * ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864794226000000000 : Int) * 1 * (39293088567664094941 : Int) = (864794226000000000 : Int) * 39293088567664094941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082F02AtanReduced - ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082F02AtanReduced * ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864794226000000000) (39293088567664094941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082F02AtanRatio = N3.frac (864794226000000000) (39293088567664094941) := rfl
  have hInt35 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39293088567664094941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864794226000000000 : Int) * 39293088567664094941 = (864794226000000000 : Int) * 39293088567664094941 := rfl
  have hBridge38 : ((q11EdgeS001G021082F02AtanReduced - ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082F02AtanReduced * ((q11EdgeS001G021082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082F02AtanDown_exact : rdn q11EdgeS001G021082F02AtanRatio = q11EdgeS001G021082F02AtanDown := by
  have hBridge1 : q11EdgeS001G021082F02AtanRatio = N3.frac (864794226000000000) (39293088567664094941) := rfl
  have hInt2 : 0 < (39293088567664094941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24198945457 : Int) * 39293088567664094941 ≤ (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34572334001471366963 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 < ((24198945457 : Int)+1) * 39293088567664094941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4720754566192727977 rfl
  have hBridge5 : (rdn q11EdgeS001G021082F02AtanRatio) = N3.frac (24198945457) 1099511627776 := root129_rdn_cert (24198945457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24198945457 : Int) * 1099511627776 = (24198945457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082F02AtanRatio) = q11EdgeS001G021082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082F02AtanUp_exact : rup q11EdgeS001G021082F02AtanRatio = q11EdgeS001G021082F02AtanUp := by
  have hBridge1 : q11EdgeS001G021082F02AtanRatio = N3.frac (864794226000000000) (39293088567664094941) := rfl
  have hInt2 : 0 < (39293088567664094941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24198945458 : Int)-1) * 39293088567664094941 < (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34572334001471366962 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 ≤ (24198945458 : Int) * 39293088567664094941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4720754566192727978 rfl
  have hBridge5 : (rup q11EdgeS001G021082F02AtanRatio) = N3.frac (24198945458) 1099511627776 := root129_rup_cert (24198945458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082F02AtanUp = N3.frac (12099472729) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24198945458 : Int) * 549755813888 = (12099472729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082F02AtanRatio) = q11EdgeS001G021082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082F02AtanH0 : Rat := ((8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G021082F02AtanH1 : Rat := ((2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G021082F02AtanH2 : Rat := ((1224001535016345889507578702250104196010012213801961630162854279720858266213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082F02AtanH3 : Rat := ((144634172811020250438929480567487554575864466157439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G021082F02AtanH4 : Rat := ((13292913715109843173318295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082F02AtanP1 : Rat := ((585588961230860938849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082F02AtanP2 : Rat := ((342914431515438755685437664864241717444801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082F02AtanP3 : Rat := ((200806905742196984005493589973817989199381655459539940193974049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082F02AtanP4 : Rat := ((117590307341556536508116854528332580253382199778626561945848638941667249124481929601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082F02AtanP5 : Rat := ((68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082F02AtanP6 : Rat := ((40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082F02AtanH6_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 6 0 = q11EdgeS001G021082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082F02AtanH5_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 5 1 = q11EdgeS001G021082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-585588961230860938849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH6)) = q11EdgeS001G021082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F02AtanDown ^ 2) 5 0 q11EdgeS001G021082F02AtanH6 q11EdgeS001G021082F02AtanH5 q11EdgeS001G021082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2e910cc695ec444 : q11EdgeS001G021082F02AtanH4 = N3.frac (13292913715109843173318295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanH4_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 4 2 = q11EdgeS001G021082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH4 = N3.frac (13292913715109843173318295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2e910cc695ec444
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-585588961230860938849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-585588961230860938849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH5) = N3.frac (-585588961230860938849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-585588961230860938849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292913715109843173318295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH5)) = N3.frac (13292913715109843173318295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292913715109843173318295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292913715109843173318295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH5)) = q11EdgeS001G021082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F02AtanDown ^ 2) 4 1 q11EdgeS001G021082F02AtanH5 q11EdgeS001G021082F02AtanH4 q11EdgeS001G021082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_551d215a4995992e : q11EdgeS001G021082F02AtanH3 = N3.frac (144634172811020250438929480567487554575864466157439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanH3_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 3 3 = q11EdgeS001G021082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH3 = N3.frac (144634172811020250438929480567487554575864466157439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_551d215a4995992e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F02AtanH4 = N3.frac (13292913715109843173318295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2e910cc695ec444
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-585588961230860938849 : Int) * (13292913715109843173318295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7784183534162637605045410203494910010407942455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH4) = N3.frac (-7784183534162637605045410203494910010407942455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7784183534162637605045410203494910010407942455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144634172811020250438929480567487554575864466157439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH4)) = N3.frac (144634172811020250438929480567487554575864466157439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144634172811020250438929480567487554575864466157439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144634172811020250438929480567487554575864466157439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH4)) = q11EdgeS001G021082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F02AtanDown ^ 2) 3 2 q11EdgeS001G021082F02AtanH4 q11EdgeS001G021082F02AtanH3 q11EdgeS001G021082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1350d3809028d91 : q11EdgeS001G021082F02AtanH2 = N3.frac (1224001535016345889507578702250104196010012213801961630162854279720858266213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanH2_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 2 4 = q11EdgeS001G021082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH2 = N3.frac (1224001535016345889507578702250104196010012213801961630162854279720858266213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1350d3809028d91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F02AtanH3 = N3.frac (144634172811020250438929480567487554575864466157439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_551d215a4995992e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-585588961230860938849 : Int) * (144634172811020250438929480567487554575864466157439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-84696175014890178729293152947667091686825346568461563083763554985447711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH3) = N3.frac (-84696175014890178729293152947667091686825346568461563083763554985447711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-84696175014890178729293152947667091686825346568461563083763554985447711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224001535016345889507578702250104196010012213801961630162854279720858266213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH3)) = N3.frac (1224001535016345889507578702250104196010012213801961630162854279720858266213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224001535016345889507578702250104196010012213801961630162854279720858266213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224001535016345889507578702250104196010012213801961630162854279720858266213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH3)) = q11EdgeS001G021082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F02AtanDown ^ 2) 2 3 q11EdgeS001G021082F02AtanH3 q11EdgeS001G021082F02AtanH2 q11EdgeS001G021082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93814c7812223186 : q11EdgeS001G021082F02AtanH1 = N3.frac (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanH1_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 1 5 = q11EdgeS001G021082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH1 = N3.frac (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93814c7812223186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F02AtanH2 = N3.frac (1224001535016345889507578702250104196010012213801961630162854279720858266213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1350d3809028d91
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-585588961230860938849 : Int) * (1224001535016345889507578702250104196010012213801961630162854279720858266213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-716761787435201250979854574489408515785459481376546310251209876153411817921867075678995555808837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH2) = N3.frac (-716761787435201250979854574489408515785459481376546310251209876153411817921867075678995555808837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-716761787435201250979854574489408515785459481376546310251209876153411817921867075678995555808837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH2)) = N3.frac (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH2)) = q11EdgeS001G021082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F02AtanDown ^ 2) 1 4 q11EdgeS001G021082F02AtanH2 q11EdgeS001G021082F02AtanH1 q11EdgeS001G021082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4ffb363c76328580 : q11EdgeS001G021082F02AtanH0 = N3.frac (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanH0_exact : hsum (-q11EdgeS001G021082F02AtanDown ^ 2) 0 6 = q11EdgeS001G021082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge8 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (-585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F02AtanH0 = N3.frac (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ffb363c76328580
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F02AtanH1 = N3.frac (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93814c7812223186
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-585588961230860938849 : Int) * (2466348264701215943915270216051343283850338263840557402978581847158510371458717968200842214855936443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1444266318359921495951502037135918647229387843518215670467545799626125525003837036666025595707178747452559785512053574107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH1) = N3.frac (-1444266318359921495951502037135918647229387843518215670467545799626125525003837036666025595707178747452559785512053574107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1444266318359921495951502037135918647229387843518215670467545799626125525003837036666025595707178747452559785512053574107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH1)) = N3.frac (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082F02AtanDown ^ 2)) * q11EdgeS001G021082F02AtanH1)) = q11EdgeS001G021082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F02AtanDown ^ 2) 0 5 q11EdgeS001G021082F02AtanH1 q11EdgeS001G021082F02AtanH0 q11EdgeS001G021082F02AtanH1_exact hBridge33
theorem q11EdgeS001G021082F02AtanP0_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8acda25dbc4497fa : q11EdgeS001G021082F02AtanP1 = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanP1_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP1 = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8acda25dbc4497fa
  have hBridge2 : q11EdgeS001G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge10 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (585588961230860938849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02AtanP0 * (q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585588961230860938849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (585588961230860938849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F02AtanP0 * (q11EdgeS001G021082F02AtanDown ^ 2)) = q11EdgeS001G021082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02AtanDown ^ 2) 0 q11EdgeS001G021082F02AtanP0 q11EdgeS001G021082F02AtanP1 q11EdgeS001G021082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_329bd27c7d820d61 : q11EdgeS001G021082F02AtanP2 = N3.frac (342914431515438755685437664864241717444801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanP2_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP2 = N3.frac (342914431515438755685437664864241717444801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_329bd27c7d820d61
  have hBridge2 : q11EdgeS001G021082F02AtanP1 = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8acda25dbc4497fa
  have hBridge3 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge10 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585588961230860938849 : Int) * (585588961230860938849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (342914431515438755685437664864241717444801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02AtanP1 * (q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (342914431515438755685437664864241717444801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342914431515438755685437664864241717444801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (342914431515438755685437664864241717444801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F02AtanP1 * (q11EdgeS001G021082F02AtanDown ^ 2)) = q11EdgeS001G021082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02AtanDown ^ 2) 1 q11EdgeS001G021082F02AtanP1 q11EdgeS001G021082F02AtanP2 q11EdgeS001G021082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83721565152f1497 : q11EdgeS001G021082F02AtanP3 = N3.frac (200806905742196984005493589973817989199381655459539940193974049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanP3_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP3 = N3.frac (200806905742196984005493589973817989199381655459539940193974049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83721565152f1497
  have hBridge2 : q11EdgeS001G021082F02AtanP2 = N3.frac (342914431515438755685437664864241717444801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_329bd27c7d820d61
  have hBridge3 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge10 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342914431515438755685437664864241717444801 : Int) * (585588961230860938849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (200806905742196984005493589973817989199381655459539940193974049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02AtanP2 * (q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (200806905742196984005493589973817989199381655459539940193974049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200806905742196984005493589973817989199381655459539940193974049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (200806905742196984005493589973817989199381655459539940193974049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F02AtanP2 * (q11EdgeS001G021082F02AtanDown ^ 2)) = q11EdgeS001G021082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02AtanDown ^ 2) 2 q11EdgeS001G021082F02AtanP2 q11EdgeS001G021082F02AtanP3 q11EdgeS001G021082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9f006dc1788e41c : q11EdgeS001G021082F02AtanP4 = N3.frac (117590307341556536508116854528332580253382199778626561945848638941667249124481929601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanP4_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP4 = N3.frac (117590307341556536508116854528332580253382199778626561945848638941667249124481929601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9f006dc1788e41c
  have hBridge2 : q11EdgeS001G021082F02AtanP3 = N3.frac (200806905742196984005493589973817989199381655459539940193974049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83721565152f1497
  have hBridge3 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge10 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200806905742196984005493589973817989199381655459539940193974049 : Int) * (585588961230860938849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (117590307341556536508116854528332580253382199778626561945848638941667249124481929601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02AtanP3 * (q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (117590307341556536508116854528332580253382199778626561945848638941667249124481929601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117590307341556536508116854528332580253382199778626561945848638941667249124481929601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (117590307341556536508116854528332580253382199778626561945848638941667249124481929601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F02AtanP3 * (q11EdgeS001G021082F02AtanDown ^ 2)) = q11EdgeS001G021082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02AtanDown ^ 2) 3 q11EdgeS001G021082F02AtanP3 q11EdgeS001G021082F02AtanP4 q11EdgeS001G021082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d54fec4c094907da : q11EdgeS001G021082F02AtanP5 = N3.frac (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanP5_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP5 = N3.frac (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d54fec4c094907da
  have hBridge2 : q11EdgeS001G021082F02AtanP4 = N3.frac (117590307341556536508116854528332580253382199778626561945848638941667249124481929601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9f006dc1788e41c
  have hBridge3 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge10 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117590307341556536508116854528332580253382199778626561945848638941667249124481929601 : Int) * (585588961230860938849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02AtanP4 * (q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F02AtanP4 * (q11EdgeS001G021082F02AtanDown ^ 2)) = q11EdgeS001G021082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02AtanDown ^ 2) 4 q11EdgeS001G021082F02AtanP4 q11EdgeS001G021082F02AtanP5 q11EdgeS001G021082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6665f401fffd29de : q11EdgeS001G021082F02AtanP6 = N3.frac (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanP6_exact : (q11EdgeS001G021082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G021082F02AtanP6 = N3.frac (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6665f401fffd29de
  have hBridge2 : q11EdgeS001G021082F02AtanP5 = N3.frac (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d54fec4c094907da
  have hBridge3 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198945457 : Int) * (24198945457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (585588961230860938849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F02AtanDown ^ 2) = (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanDown) := pow_two q11EdgeS001G021082F02AtanDown
  have hBridge10 : (q11EdgeS001G021082F02AtanDown ^ 2) = N3.frac (585588961230860938849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68859585926959773088960916241111021878438815652070811365390250795702737106655655696557806099421983969249 : Int) * (585588961230860938849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F02AtanP5 * (q11EdgeS001G021082F02AtanDown ^ 2)) = N3.frac (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F02AtanP5 * (q11EdgeS001G021082F02AtanDown ^ 2)) = q11EdgeS001G021082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F02AtanDown ^ 2) 5 q11EdgeS001G021082F02AtanP5 q11EdgeS001G021082F02AtanP6 q11EdgeS001G021082F02AtanP5_exact hBridge19
def q11EdgeS001G021082F02AtanSeries : QI := ⟨((3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Rat) / (45045 * 2 ^ 520)), ((3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082F02AtanShifted : QI := ⟨((3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Rat) / (45045 * 2 ^ 520)), ((3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082F02AtanPositive : QI := ⟨((4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G021082F02AtanValue : QI := ⟨((851456893405 : Rat) / 549755813888), ((425728446703 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4c96e57720badae6 : q11EdgeS001G021082F02AtanSeries.lo = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8609fdf8a5dca3ea : q11EdgeS001G021082F02AtanSeries.hi = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanSeries_exact : atser q11EdgeS001G021082F02AtanRatio = q11EdgeS001G021082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082F02AtanRatio q11EdgeS001G021082F02AtanDown q11EdgeS001G021082F02AtanUp q11EdgeS001G021082F02AtanH0 q11EdgeS001G021082F02AtanP6 q11EdgeS001G021082F02AtanSeries
    q11EdgeS001G021082F02AtanDown_exact q11EdgeS001G021082F02AtanUp_exact q11EdgeS001G021082F02AtanH0_exact q11EdgeS001G021082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02AtanDown = N3.frac (24198945457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082F02AtanUp = N3.frac (12099472729) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082F02AtanH0 = N3.frac (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ffb363c76328580
  have hBridge7 : q11EdgeS001G021082F02AtanP6 = N3.frac (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6665f401fffd29de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24198945457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24198945457 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24198945457 : Int) * (8946051561252778341661808428953300225905201184309741256287767124613717884763350902355055123519970407177951931100058010973733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (216485013786265677679585012912223771766825741911723232854690334944845081287373739838641711782288161733553340073658125817089272326680981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanH0) = N3.frac (216485013786265677679585012912223771766825741911723232854690334944845081287373739838641711782288161733553340073658125817089272326680981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24198945457 : Int) * (40323413393755584067811704666813750708733396921464848457726571965828161971110134787282571470863012466823435715660051685454401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) = N3.frac (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) / (13 : Rat)) = N3.frac (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((216485013786265677679585012912223771766825741911723232854690334944845081287373739838641711782288161733553340073658125817089272326680981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanH0) - ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) / (13 : Rat))) = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((216485013786265677679585012912223771766825741911723232854690334944845081287373739838641711782288161733553340073658125817089272326680981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (975784081355554643246153630578418311378234565656859580371295885220660959373455761457369244270118303403371342932603351490111970059606257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3402286195435991899104550291397046892518088200744463562047864824311989722456219394473306640759369604330899764770859162085854321990286714694274650321634047383033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanH0) + ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) / (13 : Rat))) = N3.frac (3402286195435991899104550291397046892518088200744463562047864824311989722456219394473306640759369604330899764770859162085854321990286714694274650321634047383033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12099472729 : Int) * 1099511627776 - (24198945457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082F02AtanUp - q11EdgeS001G021082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3402286195435991899104550291397046892518088200744463562047864824311989722456219394473306640759369604330899764770859162085854321990286714694274650321634047383033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanH0) + ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G021082F02AtanUp - q11EdgeS001G021082F02AtanDown)) = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082F02AtanSeries.lo = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c96e57720badae6
  have hBridge52 : q11EdgeS001G021082F02AtanSeries.hi = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8609fdf8a5dca3ea
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanH0) - ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) / (13 : Rat))) = q11EdgeS001G021082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanH0) + ((q11EdgeS001G021082F02AtanDown * q11EdgeS001G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G021082F02AtanUp - q11EdgeS001G021082F02AtanDown)) = q11EdgeS001G021082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80f26870629850b3 : q11EdgeS001G021082F02AtanShifted.lo = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ba7575546dfcb6c : q11EdgeS001G021082F02AtanShifted.hi = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanShifted_exact : atanS q11EdgeS001G021082F02AtanReduced = q11EdgeS001G021082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082F02AtanReduced q11EdgeS001G021082F02AtanRatio q11EdgeS001G021082F02AtanIndex q11EdgeS001G021082F02AtanSeries q11EdgeS001G021082F02AtanShifted
    q11EdgeS001G021082F02AtanIndex_exact q11EdgeS001G021082F02AtanRatio_exact q11EdgeS001G021082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02AtanSeries.lo = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c96e57720badae6
  have hBridge5 : q11EdgeS001G021082F02AtanSeries.hi = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8609fdf8a5dca3ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082F02AtanSeries.lo) = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082F02AtanSeries.hi) = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082F02AtanShifted.lo = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80f26870629850b3
  have hBridge17 : q11EdgeS001G021082F02AtanShifted.hi = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ba7575546dfcb6c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082F02AtanSeries.lo) = q11EdgeS001G021082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082F02AtanSeries.hi) = q11EdgeS001G021082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f9658c0377f076a : q11EdgeS001G021082F02AtanPositive.lo = N3.frac (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b02c3adc6800b84 : q11EdgeS001G021082F02AtanPositive.hi = N3.frac (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F02AtanPositive_exact : atanP q11EdgeS001G021082F02AtanMagnitude = q11EdgeS001G021082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082F02AtanMagnitude q11EdgeS001G021082F02AtanReduced q11EdgeS001G021082F02AtanShifted q11EdgeS001G021082F02AtanPositive
    q11EdgeS001G021082F02AtanReduced_exact q11EdgeS001G021082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02AtanMagnitude = N3.frac (39293088567664094941) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (39293088567664094941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38428294341664094940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082F02AtanShifted.lo = N3.frac (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80f26870629850b3
  have hBridge24 : q11EdgeS001G021082F02AtanShifted.hi = N3.frac (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ba7575546dfcb6c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3402286195576611062553534161459630939734121376986909165384208449802440447702544264448442983117688792743394760611753566198218083318612168758748191133255888360953 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082F02AtanShifted.hi) = N3.frac (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3402286195435991899097788107713252898840392356084555123150013658771987685564246313988727460310911555904000195908067242243268958583763773468448174369120976022023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082F02AtanShifted.lo) = N3.frac (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082F02AtanPositive.lo = N3.frac (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f9658c0377f076a
  have hBridge46 : q11EdgeS001G021082F02AtanPositive.hi = N3.frac (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b02c3adc6800b84
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082F02AtanShifted.hi) = q11EdgeS001G021082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082F02AtanShifted.lo) = q11EdgeS001G021082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082F02AtanValue_exact : atanI q11EdgeS001G021082F02AtanArgument = q11EdgeS001G021082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082F02AtanArgument q11EdgeS001G021082F02AtanMagnitude q11EdgeS001G021082F02AtanPositive q11EdgeS001G021082F02AtanValue
    q11EdgeS001G021082F02AtanMagnitude_exact q11EdgeS001G021082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02AtanArgument = N3.frac (39293088567664094941) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (39293088567664094941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39293088567664094941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082F02AtanPositive.lo = N3.frac (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f9658c0377f076a
  have hBridge10 : q11EdgeS001G021082F02AtanPositive.hi = N3.frac (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b02c3adc6800b84
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702913786810 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1716871464135264972368359611602389184803465852989911848677901349597921934328995466773136710332090575270653789964647906621993263493843350000128514711049877440112748749737951232 rfl
  have hInt13 : (4567381136456400475041958262593579284362759552879866200604499510954441482600426348426986177807538642921095688521642579975982418346031727752251515520653258292027195585833499307 : Int) * 1099511627776 < ((1702913786810 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1232126134518369238326522986269594891428506966290285220167595843919885002851975839721201315844316479906580023765870961350210562928344800601615155794218960959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G021082F02AtanPositive.lo) = N3.frac (1702913786810) 1099511627776 := root129_rdn_cert (1702913786810 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702913786812 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1716871480489363992752581510990117711302833104127816059336151645360556012636975346839357331559478438112052885607278700568113153536081114525354699379209397945878453218101428223 rfl
  have hInt17 : (4567381136459082572748348797571450918415458228505455713160841618226929900083827302993126305076275401706516035968802812043611849223744388225426667662944384598375490659551249749 : Int) * 1099511627776 ≤ (1702913786812 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1232126118164270217942301086881866364929139715152381009509345548157250924543995959654980694616928617065180928123240167404090672886107036076388971126059440454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G021082F02AtanPositive.hi) = N3.frac (1702913786812) 1099511627776 := root129_rup_cert (1702913786812 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082F02AtanValue.lo = N3.frac (851456893405) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G021082F02AtanValue.hi = N3.frac (425728446703) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702913786810 : Int) * 549755813888 = (851456893405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082F02AtanPositive.lo) = q11EdgeS001G021082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702913786812 : Int) * 274877906944 = (425728446703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082F02AtanPositive.hi) = q11EdgeS001G021082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082F02 : EV := ⟨⟨((3360797692477 : Rat) / 1099511627776), ((3360797692593 : Rat) / 1099511627776)⟩, ⟨((3495618840939 : Rat) / 2199023255552), ((1747809420493 : Rat) / 1099511627776)⟩, ⟨((851456893405 : Rat) / 549755813888), ((425728446703 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G021082F02AtU_exact : edge q11EdgeS001G021082F02U q11EdgeS001G021082Y = q11EdgeS001G021082F02 := by
  refine q11Edge082_exact q11EdgeS001G021082F02U q11EdgeS001G021082Y q11EdgeS001G021082F02LogArgument q11EdgeS001G021082F02AtanArgument q11EdgeS001G021082F02LogValue q11EdgeS001G021082F02AtanValue q11EdgeS001G021082F02
    q11EdgeS001G021082F02LogArgument_exact q11EdgeS001G021082F02AtanArgument_exact q11EdgeS001G021082F02LogValue_exact q11EdgeS001G021082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F02U = N3.frac (39293088567664094941) (8017826439554045000) := rfl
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
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (39293088567664094941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39293088567664094941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082F02LogValue.lo = N3.frac (3495618840939) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G021082F02LogValue.hi = N3.frac (1747809420493) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495618840939 : Int) * (2199023255552 : Int) = (3495618840939 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) = N3.frac (3495618840939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747809420493 : Int) * (1099511627776 : Int) = (1747809420493 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) = N3.frac (1747809420493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082F02AtanValue.lo = N3.frac (851456893405) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G021082F02AtanValue.hi = N3.frac (425728446703) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495618840939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296595585387 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296595585387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39293088567664094941 : Int) * (1296595585387 : Int) * (17631386799559036978950307840000 : Int) = (50947245173053664539207440227167 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) - (1 : Rat))) = N3.frac (50947245173053664539207440227167) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (851456893405 : Int) * (6887260468577748819902464 : Int) = (1150523445475846061765625 : Int) * 1603565287910809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.lo) = N3.frac (1150523445475846061765625) (6887260468577748819902464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6887260468577748819902464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50947245173053664539207440227167 : Int) * 6887260468577748819902464 + (1150523445475846061765625 : Int) * 17631386799559036978950307840000) * (17631386799559036978950307840000 : Int) = (53892585193471830457327440227167 : Int) * 17631386799559036978950307840000 * 6887260468577748819902464 := rfl
  have hBridge57 : ((q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.lo)) = N3.frac (53892585193471830457327440227167) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747809420493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648297792717 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) - (1 : Rat)) = N3.frac (648297792717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39293088567664094941 : Int) * (648297792717 : Int) * (8815693399779518489475153920000 : Int) = (25473622587450219850943826344697 : Int) * 8017826439554045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) - (1 : Rat))) = N3.frac (25473622587450219850943826344697) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3443630234288874409951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (425728446703 : Int) * (3443630234288874409951232 : Int) = (575261722738598651371875 : Int) * 1603565287910809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.hi) = N3.frac (575261722738598651371875) (3443630234288874409951232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3443630234288874409951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25473622587450219850943826344697 : Int) * 3443630234288874409951232 + (575261722738598651371875 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (26946292597661032398455826344697 : Int) * 8815693399779518489475153920000 * 3443630234288874409951232 := rfl
  have hBridge77 : ((q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.hi)) = N3.frac (26946292597661032398455826344697) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17631386799559036978950307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3360797692477 : Int) * 17631386799559036978950307840000 ≤ (53892585193471830457327440227167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3518594949880500482929267310592 rfl
  have hInt80 : (53892585193471830457327440227167 : Int) * 1099511627776 < ((3360797692477 : Int)+1) * 17631386799559036978950307840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14112791849678536496021040529407 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.lo))) = N3.frac (3360797692477) 1099511627776 := root129_rdn_cert (3360797692477 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3360797692593 : Int)-1) * 8815693399779518489475153920000 < (26946292597661032398455826344697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5131641741940521638938774863871 rfl
  have hInt84 : (26946292597661032398455826344697 : Int) * 1099511627776 ≤ (3360797692593 : Int) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3684051657838996850536379056128 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.hi))) = N3.frac (3360797692593) 1099511627776 := root129_rup_cert (3360797692593 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082F02.g.lo = N3.frac (3360797692477) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3360797692477 : Int) * 1099511627776 = (3360797692477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.lo))) = q11EdgeS001G021082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082F02.g.hi = N3.frac (3360797692593) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3360797692593 : Int) * 1099511627776 = (3360797692593 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F02AtanValue.hi))) = q11EdgeS001G021082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082F02.l.lo = N3.frac (3495618840939) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495618840939 : Int) * 2199023255552 = (3495618840939 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.lo) = q11EdgeS001G021082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082F02.l.hi = N3.frac (1747809420493) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747809420493 : Int) * 1099511627776 = (1747809420493 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F02LogValue.hi) = q11EdgeS001G021082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082F02.a.lo = N3.frac (851456893405) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851456893405 : Int) * 549755813888 = (851456893405 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G021082F02AtanValue.lo = q11EdgeS001G021082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082F02.a.hi = N3.frac (425728446703) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425728446703 : Int) * 274877906944 = (425728446703 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G021082F02AtanValue.hi = q11EdgeS001G021082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082F02_exact : edge (q11EdgeS001G021082X + frequencyEdge 2) q11EdgeS001G021082Y = q11EdgeS001G021082F02 := by
  rw [q11EdgeS001G021082F02U_exact]
  exact q11EdgeS001G021082F02AtU_exact

end Li2Lean.P0.Q11Data
end
