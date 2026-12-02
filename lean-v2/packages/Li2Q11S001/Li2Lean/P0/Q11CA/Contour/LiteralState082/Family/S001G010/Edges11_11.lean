/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082F02U : Rat := ((1534352752471984927949 : Rat) / 312969296311169005000)
def q11EdgeS001G010082F02LogArgument : Rat := ((2355007443013794181400065753507022721346601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082F02AtanArgument : Rat := ((1534352752471984927949 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082F02U_exact : q11EdgeS001G010082X + frequencyEdge 2 = q11EdgeS001G010082F02U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 2 + (5 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (1534352752471984927949 : Int) * 312969296311169005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G010082X + frequencyEdge 2) = N3.frac (1534352752471984927949) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082F02U = N3.frac (1534352752471984927949) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1534352752471984927949 : Int) * 312969296311169005000 = (1534352752471984927949 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X + frequencyEdge 2) = q11EdgeS001G010082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082F02LogArgument_exact : q11EdgeS001G010082F02U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082F02LogArgument := by
  have hBridge1 : q11EdgeS001G010082F02U = N3.frac (1534352752471984927949) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1534352752471984927949 : Int) * (1534352752471984927949 : Int) * (97949780433508304960567109672690025000000 : Int) = (2354238369018356250424909503507022721346601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082F02U * q11EdgeS001G010082F02U) = N3.frac (2354238369018356250424909503507022721346601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02U ^ 2) = (q11EdgeS001G010082F02U * q11EdgeS001G010082F02U) := pow_two q11EdgeS001G010082F02U
  have hBridge8 : (q11EdgeS001G010082F02U ^ 2) = N3.frac (2354238369018356250424909503507022721346601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2354238369018356250424909503507022721346601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (2355007443013794181400065753507022721346601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082F02U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (2355007443013794181400065753507022721346601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082F02LogArgument = N3.frac (2355007443013794181400065753507022721346601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2355007443013794181400065753507022721346601 : Int) * 97949780433508304960567109672690025000000 = (2355007443013794181400065753507022721346601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082F02U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082F02AtanArgument_exact : q11EdgeS001G010082F02U / q11EdgeS001G010082Y = q11EdgeS001G010082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G010082F02U = N3.frac (1534352752471984927949) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1534352752471984927949 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (1534352752471984927949 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082F02U / q11EdgeS001G010082Y) = N3.frac (1534352752471984927949) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082F02AtanArgument = N3.frac (1534352752471984927949) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534352752471984927949 : Int) * 27732183387500000000 = (1534352752471984927949 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082F02U / q11EdgeS001G010082Y) = q11EdgeS001G010082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082F02LogK : Int := 5
def q11EdgeS001G010082F02LogDown : Rat := ((826111495487 : Rat) / 1099511627776)
def q11EdgeS001G010082F02LogUp : Rat := ((12907992117 : Rat) / 17179869184)
def q11EdgeS001G010082F02LogY : Rat := ((-273400132289 : Rat) / 1925623123263)
theorem q11EdgeS001G010082F02LogK_exact : logRed q11EdgeS001G010082F02LogArgument = q11EdgeS001G010082F02LogK := by
  have hBridge1 : q11EdgeS001G010082F02LogArgument = N3.frac (2355007443013794181400065753507022721346601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-41948959974093432572872294456158560786599 : Int) * 2355007443013794181400065753507022721346601 + (1008579218130457313735375520762789629830923 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082F02LogArgument.num = (2355007443013794181400065753507022721346601 : Int) ∧ q11EdgeS001G010082F02LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-41948959974093432572872294456158560786599) (1008579218130457313735375520762789629830923) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2355007443013794181400065753507022721346601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2355007443013794181400065753507022721346601 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2355007443013794181400065753507022721346601 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1567196486936132879369073754763040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2355007443013794181400065753507022721346601 : Int) * 1 * (1567196486936132879369073754763040400000000 : Int) = (2355007443013794181400065753507022721346601 : Int) * 97949780433508304960567109672690025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082F02LogArgument / pow2z (4 : Int)) = N3.frac (2355007443013794181400065753507022721346601) (1567196486936132879369073754763040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1567196486936132879369073754763040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567196486936132879369073754763040399999999 rfl
  have hInt41 : (4 : Int) * 1567196486936132879369073754763040400000000 < (2355007443013794181400065753507022721346601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796236381296851026723902241468906564039802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G010082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2355007443013794181400065753507022721346601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G010082F02LogDown_exact : rdn (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK) = q11EdgeS001G010082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogArgument = N3.frac (2355007443013794181400065753507022721346601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3134392973872265758738147509526080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2355007443013794181400065753507022721346601 : Int) * 1 * (3134392973872265758738147509526080800000000 : Int) = (2355007443013794181400065753507022721346601 : Int) * 97949780433508304960567109672690025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK) = N3.frac (2355007443013794181400065753507022721346601) (3134392973872265758738147509526080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3134392973872265758738147509526080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826111495487 : Int) * 3134392973872265758738147509526080800000000 ≤ (2355007443013794181400065753507022721346601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3129616348749942181343344677221178594789376 rfl
  have hInt18 : (2355007443013794181400065753507022721346601 : Int) * 1099511627776 < ((826111495487 : Int)+1) * 3134392973872265758738147509526080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4776625122323577394802832304902205210623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK)) = N3.frac (826111495487) 1099511627776 := root129_rdn_cert (826111495487 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F02LogDown = N3.frac (826111495487) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826111495487 : Int) * 1099511627776 = (826111495487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK)) = q11EdgeS001G010082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F02LogUp_exact : rup (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK) = q11EdgeS001G010082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogArgument = N3.frac (2355007443013794181400065753507022721346601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3134392973872265758738147509526080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2355007443013794181400065753507022721346601 : Int) * 1 * (3134392973872265758738147509526080800000000 : Int) = (2355007443013794181400065753507022721346601 : Int) * 97949780433508304960567109672690025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK) = N3.frac (2355007443013794181400065753507022721346601) (3134392973872265758738147509526080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3134392973872265758738147509526080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826111495488 : Int)-1) * 3134392973872265758738147509526080800000000 < (2355007443013794181400065753507022721346601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129616348749942181343344677221178594789375 rfl
  have hInt18 : (2355007443013794181400065753507022721346601 : Int) * 1099511627776 ≤ (826111495488 : Int) * 3134392973872265758738147509526080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4776625122323577394802832304902205210624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK)) = N3.frac (826111495488) 1099511627776 := root129_rup_cert (826111495488 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F02LogUp = N3.frac (12907992117) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826111495488 : Int) * 17179869184 = (12907992117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082F02LogArgument / pow2z q11EdgeS001G010082F02LogK)) = q11EdgeS001G010082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F02LogY_exact : logCoordinate q11EdgeS001G010082F02LogDown = q11EdgeS001G010082F02LogY := by
  have hBridge1 : q11EdgeS001G010082F02LogDown = N3.frac (826111495487) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826111495487 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273400132289 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082F02LogDown - (1 : Rat)) = N3.frac (-273400132289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826111495487 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925623123263 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082F02LogDown + (1 : Rat)) = N3.frac (1925623123263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273400132289 : Int) * 1099511627776 * (1925623123263 : Int) = (-273400132289 : Int) * 1099511627776 * (1925623123263 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082F02LogDown - (1 : Rat)) / (q11EdgeS001G010082F02LogDown + (1 : Rat))) = N3.frac (-273400132289) (1925623123263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082F02LogDown = ((q11EdgeS001G010082F02LogDown - (1 : Rat)) / (q11EdgeS001G010082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082F02LogDown = N3.frac (-273400132289) (1925623123263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt23 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273400132289 : Int) * 1925623123263 = (-273400132289 : Int) * 1925623123263 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082F02LogDown = q11EdgeS001G010082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082F02LogH0 : Rat := ((38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564 : Rat) / 38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695)
def q11EdgeS001G010082F02LogH1 : Rat := ((3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589 : Rat) / 10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655)
def q11EdgeS001G010082F02LogH2 : Rat := ((569019839897234117760093444758995818349652159085128640704667111383850840224 : Rat) / 2804080284202377742263772335197487664953801033961333624480327458853982829495)
def q11EdgeS001G010082F02LogH3 : Rat := ((21950616495572055926784847512849454496270901866065 : Rat) / 151243895508811886238774194715255067103220769020171)
def q11EdgeS001G010082F02LogH4 : Rat := ((4606777470257493790317172 : Rat) / 40788268541296659809438859)
def q11EdgeS001G010082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F02LogP1 : Rat := ((74747632335642700379521 : Rat) / 3708024412845150891767169)
def q11EdgeS001G010082F02LogP2 : Rat := ((5587208539784418215565414406600906437436189441 : Rat) / 13749445046255626021706744974114097009383706274561)
def q11EdgeS001G010082F02LogP3 : Rat := ((417630609714368813987942788021182828891939011934200025730950752837761 : Rat) / 50983277894588686222977678821772502999160018799296974990551408342799687809)
def q11EdgeS001G010082F02LogP4 : Rat := ((31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481 : Rat) / 189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721)
def q11EdgeS001G010082F02LogP5 : Rat := ((2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601 : Rat) / 700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849)
def q11EdgeS001G010082F02LogP6 : Rat := ((174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121 : Rat) / 2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481)
theorem q11EdgeS001G010082F02LogH6_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 6 0 = q11EdgeS001G010082F02LogH6 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082F02LogH5_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 5 1 = q11EdgeS001G010082F02LogH5 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74747632335642700379521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3708024412845150891767169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH6)) = q11EdgeS001G010082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 5 0 q11EdgeS001G010082F02LogH6 q11EdgeS001G010082F02LogH5 q11EdgeS001G010082F02LogH6_exact hBridge32
theorem q11EdgeS001G010082F02LogH4_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 4 2 = q11EdgeS001G010082F02LogH4 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH4 = N3.frac (4606777470257493790317172) (40788268541296659809438859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40788268541296659809438859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74747632335642700379521 : Int) * (1 : Int) * (40788268541296659809438859 : Int) = (74747632335642700379521 : Int) * 3708024412845150891767169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH5) = N3.frac (74747632335642700379521) (40788268541296659809438859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40788268541296659809438859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40788268541296659809438859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40788268541296659809438859 + (74747632335642700379521 : Int) * 9) * (40788268541296659809438859 : Int) = (4606777470257493790317172 : Int) * 9 * 40788268541296659809438859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH5)) = N3.frac (4606777470257493790317172) (40788268541296659809438859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40788268541296659809438859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40788268541296659809438859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4606777470257493790317172 : Int) * 40788268541296659809438859 = (4606777470257493790317172 : Int) * 40788268541296659809438859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH5)) = q11EdgeS001G010082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 4 1 q11EdgeS001G010082F02LogH5 q11EdgeS001G010082F02LogH4 q11EdgeS001G010082F02LogH5_exact hBridge32
theorem q11EdgeS001G010082F02LogH3_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 3 3 = q11EdgeS001G010082F02LogH3 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH3 = N3.frac (21950616495572055926784847512849454496270901866065) (151243895508811886238774194715255067103220769020171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F02LogH4 = N3.frac (4606777470257493790317172) (40788268541296659809438859) := rfl
  have hInt19 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40788268541296659809438859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151243895508811886238774194715255067103220769020171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74747632335642700379521 : Int) * (4606777470257493790317172 : Int) * (151243895508811886238774194715255067103220769020171 : Int) = (344345708598929321245676839241587767239363434612 : Int) * 3708024412845150891767169 * 40788268541296659809438859 := rfl
  have hBridge23 : ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH4) = N3.frac (344345708598929321245676839241587767239363434612) (151243895508811886238774194715255067103220769020171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151243895508811886238774194715255067103220769020171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151243895508811886238774194715255067103220769020171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151243895508811886238774194715255067103220769020171 + (344345708598929321245676839241587767239363434612 : Int) * 7) * (151243895508811886238774194715255067103220769020171 : Int) = (21950616495572055926784847512849454496270901866065 : Int) * 7 * 151243895508811886238774194715255067103220769020171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH4)) = N3.frac (21950616495572055926784847512849454496270901866065) (151243895508811886238774194715255067103220769020171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151243895508811886238774194715255067103220769020171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151243895508811886238774194715255067103220769020171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21950616495572055926784847512849454496270901866065 : Int) * 151243895508811886238774194715255067103220769020171 = (21950616495572055926784847512849454496270901866065 : Int) * 151243895508811886238774194715255067103220769020171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH4)) = q11EdgeS001G010082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 3 2 q11EdgeS001G010082F02LogH4 q11EdgeS001G010082F02LogH3 q11EdgeS001G010082F02LogH4_exact hBridge32
theorem q11EdgeS001G010082F02LogH2_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 2 4 = q11EdgeS001G010082F02LogH2 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH2 = N3.frac (569019839897234117760093444758995818349652159085128640704667111383850840224) (2804080284202377742263772335197487664953801033961333624480327458853982829495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F02LogH3 = N3.frac (21950616495572055926784847512849454496270901866065) (151243895508811886238774194715255067103220769020171) := rfl
  have hInt19 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151243895508811886238774194715255067103220769020171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560816056840475548452754467039497532990760206792266724896065491770796565899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74747632335642700379521 : Int) * (21950616495572055926784847512849454496270901866065 : Int) * (560816056840475548452754467039497532990760206792266724896065491770796565899 : Int) = (1640756611351713861467795543899657071778390458572383161720323922610854865 : Int) * 3708024412845150891767169 * 151243895508811886238774194715255067103220769020171 := rfl
  have hBridge23 : ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH3) = N3.frac (1640756611351713861467795543899657071778390458572383161720323922610854865) (560816056840475548452754467039497532990760206792266724896065491770796565899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (560816056840475548452754467039497532990760206792266724896065491770796565899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2804080284202377742263772335197487664953801033961333624480327458853982829495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 560816056840475548452754467039497532990760206792266724896065491770796565899 + (1640756611351713861467795543899657071778390458572383161720323922610854865 : Int) * 5) * (2804080284202377742263772335197487664953801033961333624480327458853982829495 : Int) = (569019839897234117760093444758995818349652159085128640704667111383850840224 : Int) * 5 * 560816056840475548452754467039497532990760206792266724896065491770796565899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH3)) = N3.frac (569019839897234117760093444758995818349652159085128640704667111383850840224) (2804080284202377742263772335197487664953801033961333624480327458853982829495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2804080284202377742263772335197487664953801033961333624480327458853982829495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2804080284202377742263772335197487664953801033961333624480327458853982829495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (569019839897234117760093444758995818349652159085128640704667111383850840224 : Int) * 2804080284202377742263772335197487664953801033961333624480327458853982829495 = (569019839897234117760093444758995818349652159085128640704667111383850840224 : Int) * 2804080284202377742263772335197487664953801033961333624480327458853982829495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH3)) = q11EdgeS001G010082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 2 3 q11EdgeS001G010082F02LogH3 q11EdgeS001G010082F02LogH2 q11EdgeS001G010082F02LogH3_exact hBridge32
theorem q11EdgeS001G010082F02LogH1_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 1 5 = q11EdgeS001G010082F02LogH1 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH1 = N3.frac (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589) (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F02LogH2 = N3.frac (569019839897234117760093444758995818349652159085128640704667111383850840224) (2804080284202377742263772335197487664953801033961333624480327458853982829495) := rfl
  have hInt19 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2804080284202377742263772335197487664953801033961333624480327458853982829495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74747632335642700379521 : Int) * (569019839897234117760093444758995818349652159085128640704667111383850840224 : Int) * (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) = (42532885784324729284806489569211653777177276923266299020093121805814572062906748757562419532652704 : Int) * 3708024412845150891767169 * 2804080284202377742263772335197487664953801033961333624480327458853982829495 := rfl
  have hBridge23 : ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH2) = N3.frac (42532885784324729284806489569211653777177276923266299020093121805814572062906748757562419532652704) (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 + (42532885784324729284806489569211653777177276923266299020093121805814572062906748757562419532652704 : Int) * 3) * (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) = (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589 : Int) * 3 * 10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH2)) = N3.frac (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589) (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589 : Int) * 10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 = (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589 : Int) * 10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH2)) = q11EdgeS001G010082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 1 4 q11EdgeS001G010082F02LogH2 q11EdgeS001G010082F02LogH1 q11EdgeS001G010082F02LogH2_exact hBridge32
theorem q11EdgeS001G010082F02LogH0_exact : hsum (q11EdgeS001G010082F02LogY ^ 2) 0 6 = q11EdgeS001G010082F02LogH0 := by
  have hBridge1 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt2 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge6 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge8 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F02LogH0 = N3.frac (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564) (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F02LogH1 = N3.frac (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589) (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655) := rfl
  have hInt19 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74747632335642700379521 : Int) * (3508398935584386585798102557191405180105722078835866957611286451434276036855390547246879580654602589 : Int) * (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) = (262244513723821926209153660176180886566745567095608501097475030293699936041697496732119036658899458336280813728565729179869 : Int) * 3708024412845150891767169 * 10397598149400185569539888202866580578985634405737801975773579988885384394377451395467951483365849655 := rfl
  have hBridge23 : ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH1) = N3.frac (262244513723821926209153660176180886566745567095608501097475030293699936041697496732119036658899458336280813728565729179869) (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 + (262244513723821926209153660176180886566745567095608501097475030293699936041697496732119036658899458336280813728565729179869 : Int) * 1) * (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) = (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564 : Int) * 1 * 38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH1)) = N3.frac (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564) (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564 : Int) * 38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 = (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564 : Int) * 38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F02LogY ^ 2) * q11EdgeS001G010082F02LogH1)) = q11EdgeS001G010082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 0 5 q11EdgeS001G010082F02LogH1 q11EdgeS001G010082F02LogH0 q11EdgeS001G010082F02LogH1_exact hBridge32
theorem q11EdgeS001G010082F02LogP0_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F02LogP0 := by
  have hBridge1 : q11EdgeS001G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082F02LogP1_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F02LogP1 := by
  have hBridge1 : q11EdgeS001G010082F02LogP1 = N3.frac (74747632335642700379521) (3708024412845150891767169) := rfl
  have hBridge2 : q11EdgeS001G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt4 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge8 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge10 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74747632335642700379521 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1 * 3708024412845150891767169 := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogP0 * (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74747632335642700379521 : Int) * 3708024412845150891767169 = (74747632335642700379521 : Int) * 3708024412845150891767169 := rfl
  have hBridge19 : (q11EdgeS001G010082F02LogP0 * (q11EdgeS001G010082F02LogY ^ 2)) = q11EdgeS001G010082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 0 q11EdgeS001G010082F02LogP0 q11EdgeS001G010082F02LogP1 q11EdgeS001G010082F02LogP0_exact hBridge19
theorem q11EdgeS001G010082F02LogP2_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F02LogP2 := by
  have hBridge1 : q11EdgeS001G010082F02LogP2 = N3.frac (5587208539784418215565414406600906437436189441) (13749445046255626021706744974114097009383706274561) := rfl
  have hBridge2 : q11EdgeS001G010082F02LogP1 = N3.frac (74747632335642700379521) (3708024412845150891767169) := rfl
  have hBridge3 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt4 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge8 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge10 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge9.trans hBridge8
  have hInt11 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13749445046255626021706744974114097009383706274561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74747632335642700379521 : Int) * (74747632335642700379521 : Int) * (13749445046255626021706744974114097009383706274561 : Int) = (5587208539784418215565414406600906437436189441 : Int) * 3708024412845150891767169 * 3708024412845150891767169 := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogP1 * (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (5587208539784418215565414406600906437436189441) (13749445046255626021706744974114097009383706274561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13749445046255626021706744974114097009383706274561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13749445046255626021706744974114097009383706274561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5587208539784418215565414406600906437436189441 : Int) * 13749445046255626021706744974114097009383706274561 = (5587208539784418215565414406600906437436189441 : Int) * 13749445046255626021706744974114097009383706274561 := rfl
  have hBridge19 : (q11EdgeS001G010082F02LogP1 * (q11EdgeS001G010082F02LogY ^ 2)) = q11EdgeS001G010082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 1 q11EdgeS001G010082F02LogP1 q11EdgeS001G010082F02LogP2 q11EdgeS001G010082F02LogP1_exact hBridge19
theorem q11EdgeS001G010082F02LogP3_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F02LogP3 := by
  have hBridge1 : q11EdgeS001G010082F02LogP3 = N3.frac (417630609714368813987942788021182828891939011934200025730950752837761) (50983277894588686222977678821772502999160018799296974990551408342799687809) := rfl
  have hBridge2 : q11EdgeS001G010082F02LogP2 = N3.frac (5587208539784418215565414406600906437436189441) (13749445046255626021706744974114097009383706274561) := rfl
  have hBridge3 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt4 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge8 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge10 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge9.trans hBridge8
  have hInt11 : (13749445046255626021706744974114097009383706274561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50983277894588686222977678821772502999160018799296974990551408342799687809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5587208539784418215565414406600906437436189441 : Int) * (74747632335642700379521 : Int) * (50983277894588686222977678821772502999160018799296974990551408342799687809 : Int) = (417630609714368813987942788021182828891939011934200025730950752837761 : Int) * 13749445046255626021706744974114097009383706274561 * 3708024412845150891767169 := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogP2 * (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (417630609714368813987942788021182828891939011934200025730950752837761) (50983277894588686222977678821772502999160018799296974990551408342799687809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50983277894588686222977678821772502999160018799296974990551408342799687809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50983277894588686222977678821772502999160018799296974990551408342799687809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (417630609714368813987942788021182828891939011934200025730950752837761 : Int) * 50983277894588686222977678821772502999160018799296974990551408342799687809 = (417630609714368813987942788021182828891939011934200025730950752837761 : Int) * 50983277894588686222977678821772502999160018799296974990551408342799687809 := rfl
  have hBridge19 : (q11EdgeS001G010082F02LogP2 * (q11EdgeS001G010082F02LogY ^ 2)) = q11EdgeS001G010082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 2 q11EdgeS001G010082F02LogP2 q11EdgeS001G010082F02LogP3 q11EdgeS001G010082F02LogP2_exact hBridge19
theorem q11EdgeS001G010082F02LogP4_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F02LogP4 := by
  have hBridge1 : q11EdgeS001G010082F02LogP4 = N3.frac (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481) (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721) := rfl
  have hBridge2 : q11EdgeS001G010082F02LogP3 = N3.frac (417630609714368813987942788021182828891939011934200025730950752837761) (50983277894588686222977678821772502999160018799296974990551408342799687809) := rfl
  have hBridge3 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt4 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge8 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge10 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge9.trans hBridge8
  have hInt11 : (50983277894588686222977678821772502999160018799296974990551408342799687809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (417630609714368813987942788021182828891939011934200025730950752837761 : Int) * (74747632335642700379521 : Int) * (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 : Int) = (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481 : Int) * 50983277894588686222977678821772502999160018799296974990551408342799687809 * 3708024412845150891767169 := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogP3 * (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481) (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481 : Int) * 189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 = (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481 : Int) * 189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 := rfl
  have hBridge19 : (q11EdgeS001G010082F02LogP3 * (q11EdgeS001G010082F02LogY ^ 2)) = q11EdgeS001G010082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 3 q11EdgeS001G010082F02LogP3 q11EdgeS001G010082F02LogP4 q11EdgeS001G010082F02LogP3_exact hBridge19
theorem q11EdgeS001G010082F02LogP5_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F02LogP5 := by
  have hBridge1 : q11EdgeS001G010082F02LogP5 = N3.frac (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601) (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849) := rfl
  have hBridge2 : q11EdgeS001G010082F02LogP4 = N3.frac (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481) (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721) := rfl
  have hBridge3 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt4 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge8 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge10 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge9.trans hBridge8
  have hInt11 : (189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31216899267039930825923764108179233769209121766016938342552342607925227146886924662439892481 : Int) * (74747632335642700379521 : Int) * (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 : Int) = (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601 : Int) * 189047239080003373991634330961210555981556989195232763195883272525188807170499116281235481515742721 * 3708024412845150891767169 := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogP4 * (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601) (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601 : Int) * 700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 = (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601 : Int) * 700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 := rfl
  have hBridge19 : (q11EdgeS001G010082F02LogP4 * (q11EdgeS001G010082F02LogY ^ 2)) = q11EdgeS001G010082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 4 q11EdgeS001G010082F02LogP4 q11EdgeS001G010082F02LogP5 q11EdgeS001G010082F02LogP4_exact hBridge19
theorem q11EdgeS001G010082F02LogP6_exact : (q11EdgeS001G010082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F02LogP6 := by
  have hBridge1 : q11EdgeS001G010082F02LogP6 = N3.frac (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121) (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481) := rfl
  have hBridge2 : q11EdgeS001G010082F02LogP5 = N3.frac (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601) (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849) := rfl
  have hBridge3 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hInt4 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge8 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge10 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge9.trans hBridge8
  have hInt11 : (700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2333389309071494846146377796565533322240599349138241686494500978783422783244786046876595425700941626846389134281601 : Int) * (74747632335642700379521 : Int) * (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 : Int) = (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121 : Int) * 700991777689626374497932036151259256431550043580742529959993749037159260912253084018498912028932182101508186298865238526849 * 3708024412845150891767169 := rfl
  have hBridge15 : (q11EdgeS001G010082F02LogP5 * (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121) (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121 : Int) * 2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 = (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121 : Int) * 2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 := rfl
  have hBridge19 : (q11EdgeS001G010082F02LogP5 * (q11EdgeS001G010082F02LogY ^ 2)) = q11EdgeS001G010082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02LogY ^ 2) 5 q11EdgeS001G010082F02LogP5 q11EdgeS001G010082F02LogP6 q11EdgeS001G010082F02LogP5_exact hBridge19
def q11EdgeS001G010082F02LogPositive : QI := ⟨((3496275742973 : Rat) / 1099511627776), ((1748137871509 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082F02LogPositive_exact : logPos q11EdgeS001G010082F02LogArgument q11EdgeS001G010082F02LogK = q11EdgeS001G010082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082F02LogArgument q11EdgeS001G010082F02LogK q11EdgeS001G010082F02LogDown q11EdgeS001G010082F02LogUp q11EdgeS001G010082F02LogY q11EdgeS001G010082F02LogH0 q11EdgeS001G010082F02LogP6 q11EdgeS001G010082F02LogPositive
    q11EdgeS001G010082F02LogDown_exact q11EdgeS001G010082F02LogUp_exact q11EdgeS001G010082F02LogY_exact q11EdgeS001G010082F02LogH0_exact q11EdgeS001G010082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02LogDown = N3.frac (826111495487) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F02LogUp = N3.frac (12907992117) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G010082F02LogY = N3.frac (-273400132289) (1925623123263) := rfl
  have hBridge7 : q11EdgeS001G010082F02LogH0 = N3.frac (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564) (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695) := rfl
  have hBridge8 : q11EdgeS001G010082F02LogP6 = N3.frac (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121) (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826111495487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826111495486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925623123263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925623123262 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273400132289 : Int) * 1 < (0 : Int) * 1925623123263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273400132288 rfl
  have hBridge16 : q11EdgeS001G010082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082F02LogY) = N3.frac (273400132289) (1925623123263) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273400132289) (1925623123263))
  have hInt18 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273400132289 : Int) * (38816792286653272523595415648495439990301997964036447648897131227337459286215617117749559198250169473919231060166153848156564 : Int) * (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) = (-10612516146205639517025755512212594017161827120428573451626098702506654302096501234170502374773033111486187307150584180406331016383694996 : Int) * 1925623123263 * 38554547772929450597386261988319259103735252396940839147799656197043759350173919621017440161591270015582950246437588118976695 := rfl
  have hBridge22 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0) = N3.frac (-10612516146205639517025755512212594017161827120428573451626098702506654302096501234170502374773033111486187307150584180406331016383694996) (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10612516146205639517025755512212594017161827120428573451626098702506654302096501234170502374773033111486187307150584180406331016383694996 : Int) * (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) = (-21225032292411279034051511024425188034323654240857146903252197405013308604193002468341004749546066222972374614301168360812662032767389992 : Int) * 1 * 74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) = N3.frac (-21225032292411279034051511024425188034323654240857146903252197405013308604193002468341004749546066222972374614301168360812662032767389992) (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5005261833836098237127669095925713805658814107884738005842850787150191946210655339076560882299027424268419961967694153543078581461506457892913425663748809149503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273400132289 : Int) * (174415326170395447183107332835428983018203514555977393862226947677605560673987277529324652109008827563561028272641297362139570594387493121 : Int) * (5005261833836098237127669095925713805658814107884738005842850787150191946210655339076560882299027424268419961967694153543078581461506457892913425663748809149503 : Int) = (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * 1925623123263 * 2599294624876855381833227046528135761497040562184304606518987399818265611914575811386861625209245483721992260138024001660670891842396105947863220481 := rfl
  have hBridge32 : ((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) = N3.frac (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969) (5005261833836098237127669095925713805658814107884738005842850787150191946210655339076560882299027424268419961967694153543078581461506457892913425663748809149503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925623123263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273400132289 : Int) * (-273400132289 : Int) * (3708024412845150891767169 : Int) = (74747632335642700379521 : Int) * 1925623123263 * 1925623123263 := rfl
  have hBridge37 : (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) = N3.frac (74747632335642700379521) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082F02LogY ^ 2) = (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogY) := pow_two q11EdgeS001G010082F02LogY
  have hBridge39 : (q11EdgeS001G010082F02LogY ^ 2) = N3.frac (74747632335642700379521) (3708024412845150891767169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3708024412845150891767169 - (74747632335642700379521 : Int) * 1) * (3708024412845150891767169 : Int) = (3633276780509508191387648 : Int) * 1 * 3708024412845150891767169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2)) = N3.frac (3633276780509508191387648) (3708024412845150891767169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5005261833836098237127669095925713805658814107884738005842850787150191946210655339076560882299027424268419961967694153543078581461506457892913425663748809149503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3708024412845150891767169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4904364043087159780696825473468369433699589217497515168483765599272525823514488414110141573717686176434332206485556751731779261515497181568143860393951652478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3633276780509508191387648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * 3708024412845150891767169 * (4904364043087159780696825473468369433699589217497515168483765599272525823514488414110141573717686176434332206485556751731779261515497181568143860393951652478976 : Int) = (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * 5005261833836098237127669095925713805658814107884738005842850787150191946210655339076560882299027424268419961967694153543078581461506457892913425663748809149503 * (3633276780509508191387648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))) = N3.frac (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969) (4904364043087159780696825473468369433699589217497515168483765599272525823514488414110141573717686176434332206485556751731779261515497181568143860393951652478976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4904364043087159780696825473468369433699589217497515168483765599272525823514488414110141573717686176434332206485556751731779261515497181568143860393951652478976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * (2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 : Int) = (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * 1 * 4904364043087159780696825473468369433699589217497515168483765599272525823514488414110141573717686176434332206485556751731779261515497181568143860393951652478976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2)))) = N3.frac (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969) (2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G010082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G010082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((12907992117 : Int) * 1099511627776 - (826111495487 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082F02LogUp - q11EdgeS001G010082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826111495487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826111495487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826111495487 : Int) = (1 : Int) * 1099511627776 * (826111495487 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082F02LogUp - q11EdgeS001G010082F02LogDown) / q11EdgeS001G010082F02LogDown) = N3.frac (1) (826111495487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (134870011184896893969162700520380159426738703481181667133303553979994460146648431388028893277236369851944135678352810672623929691676172493123956160833670443171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21225032292411279034051511024425188034323654240857146903252197405013308604193002468341004749546066222972374614301168360812662032767389992 : Int) * 2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 - (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * 74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785) * (134870011184896893969162700520380159426738703481181667133303553979994460146648431388028893277236369851944135678352810672623929691676172493123956160833670443171840 : Int) = (-38558208499413883598637375673683021551233778295205419351876699833203536798407782050712541789617420968078210071343441429772081486618980610772289809058285095427703 : Int) * 74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 * 2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) = N3.frac (-38558208499413883598637375673683021551233778295205419351876699833203536798407782050712541789617420968078210071343441429772081486618980610772289809058285095427703) (134870011184896893969162700520380159426738703481181667133303553979994460146648431388028893277236369851944135678352810672623929691676172493123956160833670443171840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (134870011184896893969162700520380159426738703481181667133303553979994460146648431388028893277236369851944135678352810672623929691676172493123956160833670443171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2572441314409196738608602533729174793753408498405106871286459998702897265370339038620546212715842625655062402312332356884459108193896722662428973404572876800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38558208499413883598637375673683021551233778295205419351876699833203536798407782050712541789617420968078210071343441429772081486618980610772289809058285095427703 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 134870011184896893969162700520380159426738703481181667133303553979994460146648431388028893277236369851944135678352810672623929691676172493123956160833670443171840) * (2572441314409196738608602533729174793753408498405106871286459998702897265370339038620546212715842625655062402312332356884459108193896722662428973404572876800000000000000000000 : Int) = (8179962758542708785033988931937645466198651174590031093096960658866480543642420775666631306152476997237648337184110546900048974032768108094410844568480113512184482992636057253 : Int) * 134870011184896893969162700520380159426738703481181667133303553979994460146648431388028893277236369851944135678352810672623929691676172493123956160833670443171840 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogK : Rat) * L2.lo)) = N3.frac (8179962758542708785033988931937645466198651174590031093096960658866480543642420775666631306152476997237648337184110546900048974032768108094410844568480113512184482992636057253) (2572441314409196738608602533729174793753408498405106871286459998702897265370339038620546212715842625655062402312332356884459108193896722662428973404572876800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21225032292411279034051511024425188034323654240857146903252197405013308604193002468341004749546066222972374614301168360812662032767389992 : Int) * 2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 + (47685173248215199015304857203292237423241575374728956577626304135198041611030137677620316963431916304546374685664999858253545340587194980208477483969 : Int) * 74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785) * (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 : Int) = (-12852736164722838180444567927333162419623877392882948686885504869888214447845332491166408881693062034033566425947780071449643834070363541102566120411784190730371 : Int) * 74241528698500949582293594954356108139308822830072825706422073240349016827364862402870320421756592779441603333197083973064684665409355785 * 2452182021543579890348412736734184716849794608748757584241882799636262911757244207055070786858843088217166103242778375865889630757748590784071930196975826239488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) = N3.frac (-12852736164722838180444567927333162419623877392882948686885504869888214447845332491166408881693062034033566425947780071449643834070363541102566120411784190730371) (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826111495487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12852736164722838180444567927333162419623877392882948686885504869888214447845332491166408881693062034033566425947780071449643834070363541102566120411784190730371 : Int) * 826111495487 + (1 : Int) * 44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280) * (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 : Int) = (-12852736164668418564399322995462289527720008789628135535977870360796819733948403932250264111665564561565856901832991134496831278672069599252029862611420942540931 : Int) * 44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 * 826111495487 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogUp - q11EdgeS001G010082F02LogDown) / q11EdgeS001G010082F02LogDown)) = N3.frac (-12852736164668418564399322995462289527720008789628135535977870360796819733948403932250264111665564561565856901832991134496831278672069599252029862611420942540931) (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (857480438136398912869534177909724931251136166135035623762153332900965755123446346206848737571947541885020800770777452294819702731298907554142991134857625600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12852736164668418564399322995462289527720008789628135535977870360796819733948403932250264111665564561565856901832991134496831278672069599252029862611420942540931 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280) * (857480438136398912869534177909724931251136166135035623762153332900965755123446346206848737571947541885020800770777452294819702731298907554142991134857625600000000000000000000 : Int) = (2726654252881956725151721672426815440217052511414011228655743365350074266171447997965065009939581269792518621907481797007589950426506859156542251316034528767764712033135005129 : Int) * 44956670394965631323054233506793386475579567827060555711101184659998153382216143796009631092412123283981378559450936890874643230558724164374652053611223481057280 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogUp - q11EdgeS001G010082F02LogDown) / q11EdgeS001G010082F02LogDown)) + ((q11EdgeS001G010082F02LogK : Rat) * L2.hi)) = N3.frac (2726654252881956725151721672426815440217052511414011228655743365350074266171447997965065009939581269792518621907481797007589950426506859156542251316034528767764712033135005129) (857480438136398912869534177909724931251136166135035623762153332900965755123446346206848737571947541885020800770777452294819702731298907554142991134857625600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2572441314409196738608602533729174793753408498405106871286459998702897265370339038620546212715842625655062402312332356884459108193896722662428973404572876800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496275742973 : Int) * 2572441314409196738608602533729174793753408498405106871286459998702897265370339038620546212715842625655062402312332356884459108193896722662428973404572876800000000000000000000 ≤ (8179962758542708785033988931937645466198651174590031093096960658866480543642420775666631306152476997237648337184110546900048974032768108094410844568480113512184482992636057253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1897968026136140177907345876483002836612144688956398748500716814139408888381568067987010747266967264333051358081978195034361523412003536281805760423218578442259131396761059328 rfl
  have hInt115 : (8179962758542708785033988931937645466198651174590031093096960658866480543642420775666631306152476997237648337184110546900048974032768108094410844568480113512184482992636057253 : Int) * 1099511627776 < ((3496275742973 : Int)+1) * 2572441314409196738608602533729174793753408498405106871286459998702897265370339038620546212715842625655062402312332356884459108193896722662428973404572876800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674473288273056560701256657246171957141263809448708122785743184563488376988770970633535465448875361322011044230354161850097584781893186380623212981354298357740868603238940671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogK : Rat) * L2.lo))) = N3.frac (3496275742973) 1099511627776 := root129_rdn_cert (3496275742973 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (857480438136398912869534177909724931251136166135035623762153332900965755123446346206848737571947541885020800770777452294819702731298907554142991134857625600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496275743018 : Int)-1) * 857480438136398912869534177909724931251136166135035623762153332900965755123446346206848737571947541885020800770777452294819702731298907554142991134857625600000000000000000000 < (2726654252881956725151721672426815440217052511414011228655743365350074266171447997965065009939581269792518621907481797007589950426506859156542251316034528767764712033135005129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712566165918085164905098944826078898475876848031419095165434909557631095421075131841284861615338762937341378083804313264549858457260657525613941717677569324163937752898863103 rfl
  have hInt119 : (2726654252881956725151721672426815440217052511414011228655743365350074266171447997965065009939581269792518621907481797007589950426506859156542251316034528767764712033135005129 : Int) * 1099511627776 ≤ (3496275743018 : Int) * 857480438136398912869534177909724931251136166135035623762153332900965755123446346206848737571947541885020800770777452294819702731298907554142991134857625600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144914272218313747964435233083646032775259318103616528596718423343334659702371214365563875956608778947679422686973139030269844274038250028529049417180056275836062247101136896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogUp - q11EdgeS001G010082F02LogDown) / q11EdgeS001G010082F02LogDown)) + ((q11EdgeS001G010082F02LogK : Rat) * L2.hi))) = N3.frac (3496275743018) 1099511627776 := root129_rup_cert (3496275743018 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082F02LogPositive.lo = N3.frac (3496275742973) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082F02LogPositive.hi = N3.frac (1748137871509) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496275742973 : Int) * 1099511627776 = (3496275742973 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogK : Rat) * L2.lo))) = q11EdgeS001G010082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496275743018 : Int) * 549755813888 = (1748137871509 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082F02LogY * q11EdgeS001G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F02LogY) * q11EdgeS001G010082F02LogP6) / ((1 : Rat) - (q11EdgeS001G010082F02LogY ^ 2))))) + ((q11EdgeS001G010082F02LogUp - q11EdgeS001G010082F02LogDown) / q11EdgeS001G010082F02LogDown)) + ((q11EdgeS001G010082F02LogK : Rat) * L2.hi))) = q11EdgeS001G010082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082F02LogValue : QI := ⟨((3496275742973 : Rat) / 1099511627776), ((1748137871509 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082F02LogValue_exact : logI q11EdgeS001G010082F02LogArgument = q11EdgeS001G010082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082F02LogArgument q11EdgeS001G010082F02LogK q11EdgeS001G010082F02LogPositive q11EdgeS001G010082F02LogValue q11EdgeS001G010082F02LogK_exact q11EdgeS001G010082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02LogArgument = N3.frac (2355007443013794181400065753507022721346601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (2355007443013794181400065753507022721346601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355007443013794181400065753507022721346600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F02LogPositive.lo = N3.frac (3496275742973) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082F02LogPositive.hi = N3.frac (1748137871509) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G010082F02LogValue.lo = N3.frac (3496275742973) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082F02LogValue.hi = N3.frac (1748137871509) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496275742973 : Int) * 1099511627776 = (3496275742973 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082F02LogPositive.lo = q11EdgeS001G010082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748137871509 : Int) * 549755813888 = (1748137871509 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G010082F02LogPositive.hi = q11EdgeS001G010082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082F02AtanMagnitude : Rat := ((1534352752471984927949 : Rat) / 27732183387500000000)
def q11EdgeS001G010082F02AtanReduced : Rat := ((27732183387500000000 : Rat) / 1534352752471984927949)
def q11EdgeS001G010082F02AtanRatio : Rat := ((27732183387500000000 : Rat) / 1534352752471984927949)
def q11EdgeS001G010082F02AtanDown : Rat := ((19872782219 : Rat) / 1099511627776)
def q11EdgeS001G010082F02AtanUp : Rat := ((4968195555 : Rat) / 274877906944)
def q11EdgeS001G010082F02AtanIndex : Nat := 0
theorem q11EdgeS001G010082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082F02AtanArgument = q11EdgeS001G010082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082F02AtanArgument = N3.frac (1534352752471984927949) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (1534352752471984927949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534352752471984927949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082F02AtanMagnitude = N3.frac (1534352752471984927949) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534352752471984927949 : Int) * 27732183387500000000 = (1534352752471984927949 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082F02AtanArgument = q11EdgeS001G010082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082F02AtanMagnitude = q11EdgeS001G010082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G010082F02AtanMagnitude = N3.frac (1534352752471984927949) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (1534352752471984927949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1506620569084484927948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (1534352752471984927949 : Int) = (27732183387500000000 : Int) * 1 * (1534352752471984927949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082F02AtanMagnitude) = N3.frac (27732183387500000000) (1534352752471984927949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082F02AtanReduced = N3.frac (27732183387500000000) (1534352752471984927949) := rfl
  have hInt14 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 1534352752471984927949 = (27732183387500000000 : Int) * 1534352752471984927949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082F02AtanMagnitude) = q11EdgeS001G010082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082F02AtanIndex_exact : atIdx q11EdgeS001G010082F02AtanReduced = q11EdgeS001G010082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G010082F02AtanReduced = N3.frac (27732183387500000000) (1534352752471984927949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1534352752471984927949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534352752471984927948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 1534352752471984927949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1312495285371984927948 rfl
  have hBridge13 : q11EdgeS001G010082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082F02AtanIndex]
theorem q11EdgeS001G010082F02AtanRatio_exact : (q11EdgeS001G010082F02AtanReduced - (q11EdgeS001G010082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082F02AtanReduced * ((q11EdgeS001G010082F02AtanIndex : Rat) / 4)) = q11EdgeS001G010082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G010082F02AtanReduced = N3.frac (27732183387500000000) (1534352752471984927949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 1534352752471984927949) * (1534352752471984927949 : Int) = (27732183387500000000 : Int) * 1534352752471984927949 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082F02AtanReduced - ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (1534352752471984927949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1534352752471984927949 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082F02AtanReduced * ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082F02AtanReduced * ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (1534352752471984927949 : Int) = (27732183387500000000 : Int) * 1534352752471984927949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F02AtanReduced - ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F02AtanReduced * ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (1534352752471984927949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082F02AtanRatio = N3.frac (27732183387500000000) (1534352752471984927949) := rfl
  have hInt35 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1534352752471984927949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 1534352752471984927949 = (27732183387500000000 : Int) * 1534352752471984927949 := rfl
  have hBridge38 : ((q11EdgeS001G010082F02AtanReduced - ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F02AtanReduced * ((q11EdgeS001G010082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082F02AtanDown_exact : rdn q11EdgeS001G010082F02AtanRatio = q11EdgeS001G010082F02AtanDown := by
  have hBridge1 : q11EdgeS001G010082F02AtanRatio = N3.frac (27732183387500000000) (1534352752471984927949) := rfl
  have hInt2 : 0 < (1534352752471984927949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19872782219 : Int) * 1534352752471984927949 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173700399419116661169 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((19872782219 : Int)+1) * 1534352752471984927949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360652353052868266779 rfl
  have hBridge5 : (rdn q11EdgeS001G010082F02AtanRatio) = N3.frac (19872782219) 1099511627776 := root129_rdn_cert (19872782219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19872782219 : Int) * 1099511627776 = (19872782219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082F02AtanRatio) = q11EdgeS001G010082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082F02AtanUp_exact : rup q11EdgeS001G010082F02AtanRatio = q11EdgeS001G010082F02AtanUp := by
  have hBridge1 : q11EdgeS001G010082F02AtanRatio = N3.frac (27732183387500000000) (1534352752471984927949) := rfl
  have hInt2 : 0 < (1534352752471984927949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19872782220 : Int)-1) * 1534352752471984927949 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173700399419116661168 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (19872782220 : Int) * 1534352752471984927949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360652353052868266780 rfl
  have hBridge5 : (rup q11EdgeS001G010082F02AtanRatio) = N3.frac (19872782220) 1099511627776 := root129_rup_cert (19872782220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F02AtanUp = N3.frac (4968195555) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19872782220 : Int) * 274877906944 = (4968195555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082F02AtanRatio) = q11EdgeS001G010082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082F02AtanH0 : Rat := ((8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G010082F02AtanH1 : Rat := ((2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G010082F02AtanH2 : Rat := ((1224139380826517242566866808934235612194840539442315229957459935729292234893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G010082F02AtanH3 : Rat := ((144651909194251699049485235929071553591122697672975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G010082F02AtanH4 : Rat := ((13294629668502806698692287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G010082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F02AtanP1 : Rat := ((394927473123802563961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G010082F02AtanP2 : Rat := ((155967709027951796487404275949317496009521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G010082F02AtanP3 : Rat := ((61595933215317491625364486451515357777807985764448085867472681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G010082F02AtanP4 : Rat := ((24325926259427836321930687480110965951732251303834327775307660434336919758922649441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G010082F02AtanP5 : Rat := ((9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G010082F02AtanP6 : Rat := ((3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G010082F02AtanH6_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 6 0 = q11EdgeS001G010082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082F02AtanH5_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 5 1 = q11EdgeS001G010082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-394927473123802563961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH6)) = q11EdgeS001G010082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F02AtanDown ^ 2) 5 0 q11EdgeS001G010082F02AtanH6 q11EdgeS001G010082F02AtanH5 q11EdgeS001G010082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d900157ad90a66d4 : q11EdgeS001G010082F02AtanH4 = N3.frac (13294629668502806698692287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanH4_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 4 2 = q11EdgeS001G010082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH4 = N3.frac (13294629668502806698692287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d900157ad90a66d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-394927473123802563961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-394927473123802563961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH5) = N3.frac (-394927473123802563961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-394927473123802563961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294629668502806698692287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH5)) = N3.frac (13294629668502806698692287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294629668502806698692287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294629668502806698692287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH5)) = q11EdgeS001G010082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F02AtanDown ^ 2) 4 1 q11EdgeS001G010082F02AtanH5 q11EdgeS001G010082F02AtanH4 q11EdgeS001G010082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04b89009390a8e7c : q11EdgeS001G010082F02AtanH3 = N3.frac (144651909194251699049485235929071553591122697672975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanH3_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 3 3 = q11EdgeS001G010082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH3 = N3.frac (144651909194251699049485235929071553591122697672975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04b89009390a8e7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F02AtanH4 = N3.frac (13294629668502806698692287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d900157ad90a66d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-394927473123802563961 : Int) * (13294629668502806698692287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5250414501098550382794644262923622116374868807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH4) = N3.frac (-5250414501098550382794644262923622116374868807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5250414501098550382794644262923622116374868807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144651909194251699049485235929071553591122697672975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH4)) = N3.frac (144651909194251699049485235929071553591122697672975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144651909194251699049485235929071553591122697672975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144651909194251699049485235929071553591122697672975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH4)) = q11EdgeS001G010082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F02AtanDown ^ 2) 3 2 q11EdgeS001G010082F02AtanH4 q11EdgeS001G010082F02AtanH3 q11EdgeS001G010082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac059eea2068694e : q11EdgeS001G010082F02AtanH2 = N3.frac (1224139380826517242566866808934235612194840539442315229957459935729292234893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanH2_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 2 4 = q11EdgeS001G010082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH2 = N3.frac (1224139380826517242566866808934235612194840539442315229957459935729292234893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac059eea2068694e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F02AtanH3 = N3.frac (144651909194251699049485235929071553591122697672975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04b89009390a8e7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-394927473123802563961 : Int) * (144651909194251699049485235929071553591122697672975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-57127012980619566871671816121383854721160218497741604162632353298653975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH3) = N3.frac (-57127012980619566871671816121383854721160218497741604162632353298653975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-57127012980619566871671816121383854721160218497741604162632353298653975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224139380826517242566866808934235612194840539442315229957459935729292234893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH3)) = N3.frac (1224139380826517242566866808934235612194840539442315229957459935729292234893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224139380826517242566866808934235612194840539442315229957459935729292234893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224139380826517242566866808934235612194840539442315229957459935729292234893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH3)) = q11EdgeS001G010082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F02AtanDown ^ 2) 2 3 q11EdgeS001G010082F02AtanH3 q11EdgeS001G010082F02AtanH2 q11EdgeS001G010082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d4230c5917465d6c : q11EdgeS001G010082F02AtanH1 = N3.frac (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanH1_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 1 5 = q11EdgeS001G010082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH1 = N3.frac (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4230c5917465d6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F02AtanH2 = N3.frac (1224139380826517242566866808934235612194840539442315229957459935729292234893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac059eea2068694e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-394927473123802563961 : Int) * (1224139380826517242566866808934235612194840539442315229957459935729292234893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-483446272421152699989814580347725373443165028501306120515016524443044651407035566480601268491173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH2) = N3.frac (-483446272421152699989814580347725373443165028501306120515016524443044651407035566480601268491173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-483446272421152699989814580347725373443165028501306120515016524443044651407035566480601268491173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH2)) = N3.frac (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH2)) = q11EdgeS001G010082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F02AtanDown ^ 2) 1 4 q11EdgeS001G010082F02AtanH2 q11EdgeS001G010082F02AtanH1 q11EdgeS001G010082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e386b6a1fc616139 : q11EdgeS001G010082F02AtanH0 = N3.frac (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanH0_exact : hsum (-q11EdgeS001G010082F02AtanDown ^ 2) 0 6 = q11EdgeS001G010082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge8 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (-394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F02AtanH0 = N3.frac (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e386b6a1fc616139
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F02AtanH1 = N3.frac (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4230c5917465d6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-394927473123802563961 : Int) * (2466581580216229992466260256045484966992680558293432643168318040510220738625232799710040609143254107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-974120830728511628361253466532967084557451131934429854899138441211104090876513475694080517390943444241746728993543437827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH1) = N3.frac (-974120830728511628361253466532967084557451131934429854899138441211104090876513475694080517390943444241746728993543437827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-974120830728511628361253466532967084557451131934429854899138441211104090876513475694080517390943444241746728993543437827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH1)) = N3.frac (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F02AtanDown ^ 2)) * q11EdgeS001G010082F02AtanH1)) = q11EdgeS001G010082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F02AtanDown ^ 2) 0 5 q11EdgeS001G010082F02AtanH1 q11EdgeS001G010082F02AtanH0 q11EdgeS001G010082F02AtanH1_exact hBridge33
theorem q11EdgeS001G010082F02AtanP0_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3bc0722deb614686 : q11EdgeS001G010082F02AtanP1 = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanP1_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP1 = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3bc0722deb614686
  have hBridge2 : q11EdgeS001G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge10 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (394927473123802563961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02AtanP0 * (q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (394927473123802563961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (394927473123802563961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F02AtanP0 * (q11EdgeS001G010082F02AtanDown ^ 2)) = q11EdgeS001G010082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02AtanDown ^ 2) 0 q11EdgeS001G010082F02AtanP0 q11EdgeS001G010082F02AtanP1 q11EdgeS001G010082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef7d341bcff4d8d1 : q11EdgeS001G010082F02AtanP2 = N3.frac (155967709027951796487404275949317496009521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanP2_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP2 = N3.frac (155967709027951796487404275949317496009521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef7d341bcff4d8d1
  have hBridge2 : q11EdgeS001G010082F02AtanP1 = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3bc0722deb614686
  have hBridge3 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge10 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (394927473123802563961 : Int) * (394927473123802563961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (155967709027951796487404275949317496009521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02AtanP1 * (q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (155967709027951796487404275949317496009521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155967709027951796487404275949317496009521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (155967709027951796487404275949317496009521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F02AtanP1 * (q11EdgeS001G010082F02AtanDown ^ 2)) = q11EdgeS001G010082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02AtanDown ^ 2) 1 q11EdgeS001G010082F02AtanP1 q11EdgeS001G010082F02AtanP2 q11EdgeS001G010082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e71c3ac52d0b6f1 : q11EdgeS001G010082F02AtanP3 = N3.frac (61595933215317491625364486451515357777807985764448085867472681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanP3_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP3 = N3.frac (61595933215317491625364486451515357777807985764448085867472681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e71c3ac52d0b6f1
  have hBridge2 : q11EdgeS001G010082F02AtanP2 = N3.frac (155967709027951796487404275949317496009521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef7d341bcff4d8d1
  have hBridge3 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge10 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155967709027951796487404275949317496009521 : Int) * (394927473123802563961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (61595933215317491625364486451515357777807985764448085867472681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02AtanP2 * (q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (61595933215317491625364486451515357777807985764448085867472681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61595933215317491625364486451515357777807985764448085867472681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (61595933215317491625364486451515357777807985764448085867472681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F02AtanP2 * (q11EdgeS001G010082F02AtanDown ^ 2)) = q11EdgeS001G010082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02AtanDown ^ 2) 2 q11EdgeS001G010082F02AtanP2 q11EdgeS001G010082F02AtanP3 q11EdgeS001G010082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d23073cff8fd96b1 : q11EdgeS001G010082F02AtanP4 = N3.frac (24325926259427836321930687480110965951732251303834327775307660434336919758922649441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanP4_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP4 = N3.frac (24325926259427836321930687480110965951732251303834327775307660434336919758922649441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d23073cff8fd96b1
  have hBridge2 : q11EdgeS001G010082F02AtanP3 = N3.frac (61595933215317491625364486451515357777807985764448085867472681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e71c3ac52d0b6f1
  have hBridge3 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge10 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61595933215317491625364486451515357777807985764448085867472681 : Int) * (394927473123802563961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24325926259427836321930687480110965951732251303834327775307660434336919758922649441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02AtanP3 * (q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (24325926259427836321930687480110965951732251303834327775307660434336919758922649441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24325926259427836321930687480110965951732251303834327775307660434336919758922649441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24325926259427836321930687480110965951732251303834327775307660434336919758922649441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F02AtanP3 * (q11EdgeS001G010082F02AtanDown ^ 2)) = q11EdgeS001G010082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02AtanDown ^ 2) 3 q11EdgeS001G010082F02AtanP3 q11EdgeS001G010082F02AtanP4 q11EdgeS001G010082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dde08f033f0db226 : q11EdgeS001G010082F02AtanP5 = N3.frac (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanP5_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP5 = N3.frac (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dde08f033f0db226
  have hBridge2 : q11EdgeS001G010082F02AtanP4 = N3.frac (24325926259427836321930687480110965951732251303834327775307660434336919758922649441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d23073cff8fd96b1
  have hBridge3 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge10 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24325926259427836321930687480110965951732251303834327775307660434336919758922649441 : Int) * (394927473123802563961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02AtanP4 * (q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F02AtanP4 * (q11EdgeS001G010082F02AtanDown ^ 2)) = q11EdgeS001G010082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02AtanDown ^ 2) 4 q11EdgeS001G010082F02AtanP4 q11EdgeS001G010082F02AtanP5 q11EdgeS001G010082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d77f34154a877784 : q11EdgeS001G010082F02AtanP6 = N3.frac (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanP6_exact : (q11EdgeS001G010082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G010082F02AtanP6 = N3.frac (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d77f34154a877784
  have hBridge2 : q11EdgeS001G010082F02AtanP5 = N3.frac (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dde08f033f0db226
  have hBridge3 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19872782219 : Int) * (19872782219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (394927473123802563961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F02AtanDown ^ 2) = (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanDown) := pow_two q11EdgeS001G010082F02AtanDown
  have hBridge10 : (q11EdgeS001G010082F02AtanDown ^ 2) = N3.frac (394927473123802563961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9606976589031789866121085073182624466671797757641071559745441141824727618370356695276738600870983395801 : Int) * (394927473123802563961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F02AtanP5 * (q11EdgeS001G010082F02AtanDown ^ 2)) = N3.frac (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F02AtanP5 * (q11EdgeS001G010082F02AtanDown ^ 2)) = q11EdgeS001G010082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F02AtanDown ^ 2) 5 q11EdgeS001G010082F02AtanP5 q11EdgeS001G010082F02AtanP6 q11EdgeS001G010082F02AtanP5_exact hBridge19
def q11EdgeS001G010082F02AtanSeries : QI := ⟨((2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Rat) / (45045 * 2 ^ 520)), ((2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G010082F02AtanShifted : QI := ⟨((2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Rat) / (45045 * 2 ^ 520)), ((2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G010082F02AtanPositive : QI := ⟨((4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G010082F02AtanValue : QI := ⟨((426809551881 : Rat) / 274877906944), ((853619103763 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1c6a0af4b9b919cf : q11EdgeS001G010082F02AtanSeries.lo = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff7663c314504f25 : q11EdgeS001G010082F02AtanSeries.hi = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanSeries_exact : atser q11EdgeS001G010082F02AtanRatio = q11EdgeS001G010082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082F02AtanRatio q11EdgeS001G010082F02AtanDown q11EdgeS001G010082F02AtanUp q11EdgeS001G010082F02AtanH0 q11EdgeS001G010082F02AtanP6 q11EdgeS001G010082F02AtanSeries
    q11EdgeS001G010082F02AtanDown_exact q11EdgeS001G010082F02AtanUp_exact q11EdgeS001G010082F02AtanH0_exact q11EdgeS001G010082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02AtanDown = N3.frac (19872782219) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F02AtanUp = N3.frac (4968195555) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G010082F02AtanH0 = N3.frac (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e386b6a1fc616139
  have hBridge7 : q11EdgeS001G010082F02AtanP6 = N3.frac (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d77f34154a877784
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19872782219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19872782219 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19872782219 : Int) * (8946521706740409751529398677523903177467873121021325042103335531972132906197478225916027068598286642481162744156576521110013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (177792277495608347358967642094459138012661150403180623416530592720366708821786040190623687715962724042564861024520060040627944489258847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanH0) = N3.frac (177792277495608347358967642094459138012661150403180623416530592720366708821786040190623687715962724042564861024520060040627944489258847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19872782219 : Int) * (3794058988665852622129646215932801209874080040161233586787650731667037297075230060998972694676916088758455313040622281327761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) = N3.frac (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) / (13 : Rat)) = N3.frac (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((177792277495608347358967642094459138012661150403180623416530592720366708821786040190623687715962724042564861024520060040627944489258847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanH0) - ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) / (13 : Rat))) = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((177792277495608347358967642094459138012661150403180623416530592720366708821786040190623687715962724042564861024520060040627944489258847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (75398508007795878521532559232750006382447305051098968716619218789055039025726452661554669944041933998434056530899757297065544511881659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2794189772302888843265898448833623654462500474149375687138526667346832525607998907282617751745246763898195444966844871789695557988098308187172793420573705956371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanH0) + ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) / (13 : Rat))) = N3.frac (2794189772302888843265898448833623654462500474149375687138526667346832525607998907282617751745246763898195444966844871789695557988098308187172793420573705956371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4968195555 : Int) * 1099511627776 - (19872782219 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G010082F02AtanUp - q11EdgeS001G010082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2794189772302888843265898448833623654462500474149375687138526667346832525607998907282617751745246763898195444966844871789695557988098308187172793420573705956371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanH0) + ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F02AtanUp - q11EdgeS001G010082F02AtanDown)) = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082F02AtanSeries.lo = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c6a0af4b9b919cf
  have hBridge52 : q11EdgeS001G010082F02AtanSeries.hi = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7663c314504f25
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanH0) - ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) / (13 : Rat))) = q11EdgeS001G010082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanH0) + ((q11EdgeS001G010082F02AtanDown * q11EdgeS001G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F02AtanUp - q11EdgeS001G010082F02AtanDown)) = q11EdgeS001G010082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_621a9c0b006150de : q11EdgeS001G010082F02AtanShifted.lo = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5999aa06bc285c5 : q11EdgeS001G010082F02AtanShifted.hi = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanShifted_exact : atanS q11EdgeS001G010082F02AtanReduced = q11EdgeS001G010082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082F02AtanReduced q11EdgeS001G010082F02AtanRatio q11EdgeS001G010082F02AtanIndex q11EdgeS001G010082F02AtanSeries q11EdgeS001G010082F02AtanShifted
    q11EdgeS001G010082F02AtanIndex_exact q11EdgeS001G010082F02AtanRatio_exact q11EdgeS001G010082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02AtanSeries.lo = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c6a0af4b9b919cf
  have hBridge5 : q11EdgeS001G010082F02AtanSeries.hi = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7663c314504f25
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082F02AtanSeries.lo) = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082F02AtanSeries.hi) = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082F02AtanShifted.lo = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_621a9c0b006150de
  have hBridge17 : q11EdgeS001G010082F02AtanShifted.hi = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5999aa06bc285c5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082F02AtanSeries.lo) = q11EdgeS001G010082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082F02AtanSeries.hi) = q11EdgeS001G010082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a65a8377e685106c : q11EdgeS001G010082F02AtanPositive.lo = N3.frac (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c404a8955e492c91 : q11EdgeS001G010082F02AtanPositive.hi = N3.frac (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F02AtanPositive_exact : atanP q11EdgeS001G010082F02AtanMagnitude = q11EdgeS001G010082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082F02AtanMagnitude q11EdgeS001G010082F02AtanReduced q11EdgeS001G010082F02AtanShifted q11EdgeS001G010082F02AtanPositive
    q11EdgeS001G010082F02AtanReduced_exact q11EdgeS001G010082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02AtanMagnitude = N3.frac (1534352752471984927949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (1534352752471984927949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1506620569084484927948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082F02AtanShifted.lo = N3.frac (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_621a9c0b006150de
  have hBridge24 : q11EdgeS001G010082F02AtanShifted.hi = N3.frac (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5999aa06bc285c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2794189772443508006714882318896207701678533650391821290474870292837283250854323777257754094103565952310690440807739275902059319316423762251646334232195546934291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F02AtanShifted.hi) = N3.frac (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2794189772302888843265375937173129629024346253513892729594296307522828409754792736096409600324798479581250871104132661187086409976339172869104129197106366059501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F02AtanShifted.lo) = N3.frac (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082F02AtanPositive.lo = N3.frac (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a65a8377e685106c
  have hBridge46 : q11EdgeS001G010082F02AtanPositive.hi = N3.frac (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c404a8955e492c91
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F02AtanShifted.hi) = q11EdgeS001G010082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F02AtanShifted.lo) = q11EdgeS001G010082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082F02AtanValue_exact : atanI q11EdgeS001G010082F02AtanArgument = q11EdgeS001G010082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082F02AtanArgument q11EdgeS001G010082F02AtanMagnitude q11EdgeS001G010082F02AtanPositive q11EdgeS001G010082F02AtanValue
    q11EdgeS001G010082F02AtanMagnitude_exact q11EdgeS001G010082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02AtanArgument = N3.frac (1534352752471984927949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (1534352752471984927949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534352752471984927949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F02AtanPositive.lo = N3.frac (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a65a8377e685106c
  have hBridge10 : q11EdgeS001G010082F02AtanPositive.hi = N3.frac (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c404a8955e492c91
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707238207524 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227170569608678221688301057414209976066620348891043064958563959446025761414513232395465253419187026809462152569517945858996526658128190786478075231441926080112748749737951232 rfl
  have hInt13 : (4578979655269211431154603446968644577447010722591839159644365732515208793636502331230153309021949860428128165324545074221438327388431866731345102573972432895044277800188968057 : Int) * 1099511627776 < ((1707238207524 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2721827029044955989006581540457774100165352470389154003886933234071781175766458074098872772757220028367771661161000922113207299764059959815265595273826912319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G010082F02AtanPositive.lo) = N3.frac (1707238207524) 1099511627776 := root129_rdn_cert (1707238207524 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707238207526 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227170585831921835442447206867026543505268129311861476127649534185738826033519109780198546419371512906789624291802739129519365829704851479787121584760153785878453218101428223 rfl
  have hInt17 : (4578979655271893528860874969647487815499046754326581933741051681231407577921379441853682294532187287470118279865362233221593846687112319602825044989375937675358408445195780999 : Int) * 1099511627776 ≤ (1707238207526 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2721827012821712375252435391004957532726704689968335592717847659332068111147452196714139479757035542270444189438716128842684460592483299121956548920508684614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G010082F02AtanPositive.hi) = N3.frac (1707238207526) 1099511627776 := root129_rup_cert (1707238207526 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082F02AtanValue.lo = N3.frac (426809551881) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G010082F02AtanValue.hi = N3.frac (853619103763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707238207524 : Int) * 274877906944 = (426809551881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082F02AtanPositive.lo) = q11EdgeS001G010082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707238207526 : Int) * 549755813888 = (853619103763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082F02AtanPositive.hi) = q11EdgeS001G010082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082F02 : EV := ⟨⟨((3331211456549 : Rat) / 1099511627776), ((832802864165 : Rat) / 274877906944)⟩, ⟨((3496275742973 : Rat) / 2199023255552), ((1748137871509 : Rat) / 1099511627776)⟩, ⟨((426809551881 : Rat) / 274877906944), ((853619103763 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082F02AtU_exact : edge q11EdgeS001G010082F02U q11EdgeS001G010082Y = q11EdgeS001G010082F02 := by
  refine q11Edge082_exact q11EdgeS001G010082F02U q11EdgeS001G010082Y q11EdgeS001G010082F02LogArgument q11EdgeS001G010082F02AtanArgument q11EdgeS001G010082F02LogValue q11EdgeS001G010082F02AtanValue q11EdgeS001G010082F02
    q11EdgeS001G010082F02LogArgument_exact q11EdgeS001G010082F02AtanArgument_exact q11EdgeS001G010082F02LogValue_exact q11EdgeS001G010082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F02U = N3.frac (1534352752471984927949) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (1534352752471984927949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534352752471984927949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082F02LogValue.lo = N3.frac (3496275742973) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082F02LogValue.hi = N3.frac (1748137871509) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496275742973 : Int) * (2199023255552 : Int) = (3496275742973 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) = N3.frac (3496275742973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748137871509 : Int) * (1099511627776 : Int) = (1748137871509 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) = N3.frac (1748137871509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082F02AtanValue.lo = N3.frac (426809551881) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G010082F02AtanValue.hi = N3.frac (853619103763) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496275742973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297252487421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297252487421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1534352752471984927949 : Int) * (1297252487421 : Int) * (688226760862005409793976565760000 : Int) = (1990442924725540354399061713829529 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) - (1 : Rat))) = N3.frac (1990442924725540354399061713829529) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (426809551881 : Int) * (537677156923441726401544192 : Int) = (73977254776878672355546875 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.lo) = N3.frac (73977254776878672355546875) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1990442924725540354399061713829529 : Int) * 537677156923441726401544192 + (73977254776878672355546875 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (2085133810839945055014161713829529 : Int) * 688226760862005409793976565760000 * 537677156923441726401544192 := rfl
  have hBridge57 : ((q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.lo)) = N3.frac (2085133810839945055014161713829529) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748137871509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648626243733 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) - (1 : Rat)) = N3.frac (648626243733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1534352752471984927949 : Int) * (648626243733 : Int) * (344113380431002704896988282880000 : Int) = (995221462397293114130150517793617 : Int) * 312969296311169005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) - (1 : Rat))) = N3.frac (995221462397293114130150517793617) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (853619103763 : Int) * (1075354313846883452803088384 : Int) = (147954509553930670857265625 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.hi) = N3.frac (147954509553930670857265625) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((995221462397293114130150517793617 : Int) * 1075354313846883452803088384 + (147954509553930670857265625 : Int) * 344113380431002704896988282880000) * (344113380431002704896988282880000 : Int) = (1042566905454550928804475517793617 : Int) * 344113380431002704896988282880000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.hi)) = N3.frac (1042566905454550928804475517793617) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3331211456549 : Int) * 688226760862005409793976565760000 ≤ (2085133810839945055014161713829529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280713288112511072660840203157504 rfl
  have hInt80 : (2085133810839945055014161713829529 : Int) * 1099511627776 < ((3331211456549 : Int)+1) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407513472749494337133136362602495 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.lo))) = N3.frac (3331211456549) 1099511627776 := root129_rdn_cert (3331211456549 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344113380431002704896988282880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3331211456660 : Int)-1) * 344113380431002704896988282880000 < (1042566905454550928804475517793617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307239093036111848460327994785791 rfl
  have hInt84 : (1042566905454550928804475517793617 : Int) * 1099511627776 ≤ (3331211456660 : Int) * 344113380431002704896988282880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36874287394890856436660288094208 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.hi))) = N3.frac (3331211456660) 1099511627776 := root129_rup_cert (3331211456660 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082F02.g.lo = N3.frac (3331211456549) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3331211456549 : Int) * 1099511627776 = (3331211456549 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.lo))) = q11EdgeS001G010082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082F02.g.hi = N3.frac (832802864165) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3331211456660 : Int) * 274877906944 = (832802864165 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F02AtanValue.hi))) = q11EdgeS001G010082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082F02.l.lo = N3.frac (3496275742973) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496275742973 : Int) * 2199023255552 = (3496275742973 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.lo) = q11EdgeS001G010082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082F02.l.hi = N3.frac (1748137871509) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748137871509 : Int) * 1099511627776 = (1748137871509 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F02LogValue.hi) = q11EdgeS001G010082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082F02.a.lo = N3.frac (426809551881) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426809551881 : Int) * 274877906944 = (426809551881 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G010082F02AtanValue.lo = q11EdgeS001G010082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082F02.a.hi = N3.frac (853619103763) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853619103763 : Int) * 549755813888 = (853619103763 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082F02AtanValue.hi = q11EdgeS001G010082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082F02_exact : edge (q11EdgeS001G010082X + frequencyEdge 2) q11EdgeS001G010082Y = q11EdgeS001G010082F02 := by
  rw [q11EdgeS001G010082F02U_exact]
  exact q11EdgeS001G010082F02AtU_exact

end Li2Lean.P0.Q11Data
end
