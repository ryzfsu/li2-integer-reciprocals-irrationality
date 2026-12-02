/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082F00U : Rat := ((909483843223773407709 : Rat) / 316027281943320205000)
def q11EdgeS003G010082F00LogArgument : Rat := ((832941304597261961359005079371698340628681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082F00AtanArgument : Rat := ((129926263317681915387 : Rat) / 10861318287500000000)
theorem q11EdgeS003G010082F00U_exact : q11EdgeS003G010082X + frequencyEdge 0 = q11EdgeS003G010082F00U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 2 + (1 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (909483843223773407709 : Int) * 316027281943320205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G010082X + frequencyEdge 0) = N3.frac (909483843223773407709) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082F00U = N3.frac (909483843223773407709) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (909483843223773407709 : Int) * 316027281943320205000 = (909483843223773407709 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X + frequencyEdge 0) = q11EdgeS003G010082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082F00LogArgument_exact : q11EdgeS003G010082F00U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082F00LogArgument := by
  have hBridge1 : q11EdgeS003G010082F00U = N3.frac (909483843223773407709) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (909483843223773407709 : Int) * (909483843223773407709 : Int) * (99873242932482800886878219161242025000000 : Int) = (827160861085085246658848829371698340628681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082F00U * q11EdgeS003G010082F00U) = N3.frac (827160861085085246658848829371698340628681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00U ^ 2) = (q11EdgeS003G010082F00U * q11EdgeS003G010082F00U) := pow_two q11EdgeS003G010082F00U
  have hBridge8 : (q11EdgeS003G010082F00U ^ 2) = N3.frac (827160861085085246658848829371698340628681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((827160861085085246658848829371698340628681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (832941304597261961359005079371698340628681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082F00U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (832941304597261961359005079371698340628681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082F00LogArgument = N3.frac (832941304597261961359005079371698340628681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (832941304597261961359005079371698340628681 : Int) * 99873242932482800886878219161242025000000 = (832941304597261961359005079371698340628681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082F00U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082F00AtanArgument_exact : q11EdgeS003G010082F00U / q11EdgeS003G010082Y = q11EdgeS003G010082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G010082F00U = N3.frac (909483843223773407709) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10861318287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (909483843223773407709 : Int) * 63205456388664041 * (10861318287500000000 : Int) = (129926263317681915387 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082F00U / q11EdgeS003G010082Y) = N3.frac (129926263317681915387) (10861318287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082F00AtanArgument = N3.frac (129926263317681915387) (10861318287500000000) := rfl
  have hInt10 : (10861318287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10861318287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129926263317681915387 : Int) * 10861318287500000000 = (129926263317681915387 : Int) * 10861318287500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082F00U / q11EdgeS003G010082Y) = q11EdgeS003G010082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082F00LogK : Int := 3
def q11EdgeS003G010082F00LogDown : Rat := ((1146238750701 : Rat) / 1099511627776)
def q11EdgeS003G010082F00LogUp : Rat := ((573119375351 : Rat) / 549755813888)
def q11EdgeS003G010082F00LogY : Rat := ((46727122925 : Rat) / 2245750378477)
theorem q11EdgeS003G010082F00LogK_exact : logRed q11EdgeS003G010082F00LogArgument = q11EdgeS003G010082F00LogK := by
  have hBridge1 : q11EdgeS003G010082F00LogArgument = N3.frac (832941304597261961359005079371698340628681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (611120105610932728881084831104781841721 : Int) * 832941304597261961359005079371698340628681 + (-5096732248669485007243469602319029141687 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082F00LogArgument.num = (832941304597261961359005079371698340628681 : Int) ∧ q11EdgeS003G010082F00LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (611120105610932728881084831104781841721) (-5096732248669485007243469602319029141687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 832941304597261961359005079371698340628681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (832941304597261961359005079371698340628681 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 832941304597261961359005079371698340628681 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (798985943459862407095025753289936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (832941304597261961359005079371698340628681 : Int) * 1 * (798985943459862407095025753289936200000000 : Int) = (832941304597261961359005079371698340628681 : Int) * 99873242932482800886878219161242025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082F00LogArgument / pow2z (3 : Int)) = N3.frac (832941304597261961359005079371698340628681) (798985943459862407095025753289936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (798985943459862407095025753289936200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798985943459862407095025753289936199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (832941304597261961359005079371698340628681 : Int) * 3 ≤ (4 : Int) * 798985943459862407095025753289936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697119860047663744303087775044649778113957 rfl
  have hBridge42 : (q11EdgeS003G010082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (798985943459862407095025753289936200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798985943459862407095025753289936199999999 rfl
  have hInt45 : (2 : Int) * 798985943459862407095025753289936200000000 ≤ (832941304597261961359005079371698340628681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 900852026872061069886963731535222621886043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G010082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 832941304597261961359005079371698340628681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G010082F00LogDown_exact : rdn (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK) = q11EdgeS003G010082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogArgument = N3.frac (832941304597261961359005079371698340628681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798985943459862407095025753289936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (832941304597261961359005079371698340628681 : Int) * 1 * (798985943459862407095025753289936200000000 : Int) = (832941304597261961359005079371698340628681 : Int) * 99873242932482800886878219161242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK) = N3.frac (832941304597261961359005079371698340628681) (798985943459862407095025753289936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (798985943459862407095025753289936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1146238750701 : Int) * 798985943459862407095025753289936200000000 ≤ (832941304597261961359005079371698340628681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508024200569089893350211326283885301843456 rfl
  have hInt18 : (832941304597261961359005079371698340628681 : Int) * 1099511627776 < ((1146238750701 : Int)+1) * 798985943459862407095025753289936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290961742890772513744814427006050898156543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK)) = N3.frac (1146238750701) 1099511627776 := root129_rdn_cert (1146238750701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F00LogDown = N3.frac (1146238750701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1146238750701 : Int) * 1099511627776 = (1146238750701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK)) = q11EdgeS003G010082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F00LogUp_exact : rup (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK) = q11EdgeS003G010082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogArgument = N3.frac (832941304597261961359005079371698340628681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798985943459862407095025753289936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (832941304597261961359005079371698340628681 : Int) * 1 * (798985943459862407095025753289936200000000 : Int) = (832941304597261961359005079371698340628681 : Int) * 99873242932482800886878219161242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK) = N3.frac (832941304597261961359005079371698340628681) (798985943459862407095025753289936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (798985943459862407095025753289936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1146238750702 : Int)-1) * 798985943459862407095025753289936200000000 < (832941304597261961359005079371698340628681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508024200569089893350211326283885301843455 rfl
  have hInt18 : (832941304597261961359005079371698340628681 : Int) * 1099511627776 ≤ (1146238750702 : Int) * 798985943459862407095025753289936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290961742890772513744814427006050898156544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK)) = N3.frac (1146238750702) 1099511627776 := root129_rup_cert (1146238750702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F00LogUp = N3.frac (573119375351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1146238750702 : Int) * 549755813888 = (573119375351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082F00LogArgument / pow2z q11EdgeS003G010082F00LogK)) = q11EdgeS003G010082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F00LogY_exact : logCoordinate q11EdgeS003G010082F00LogDown = q11EdgeS003G010082F00LogY := by
  have hBridge1 : q11EdgeS003G010082F00LogDown = N3.frac (1146238750701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1146238750701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (46727122925 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082F00LogDown - (1 : Rat)) = N3.frac (46727122925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1146238750701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2245750378477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082F00LogDown + (1 : Rat)) = N3.frac (2245750378477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46727122925 : Int) * 1099511627776 * (2245750378477 : Int) = (46727122925 : Int) * 1099511627776 * (2245750378477 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082F00LogDown - (1 : Rat)) / (q11EdgeS003G010082F00LogDown + (1 : Rat))) = N3.frac (46727122925) (2245750378477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082F00LogDown = ((q11EdgeS003G010082F00LogDown - (1 : Rat)) / (q11EdgeS003G010082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082F00LogDown = N3.frac (46727122925) (2245750378477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt23 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46727122925 : Int) * 2245750378477 = (46727122925 : Int) * 2245750378477 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082F00LogDown = q11EdgeS003G010082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082F00LogH0 : Rat := ((323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876 : Rat) / 323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251)
def q11EdgeS003G010082F00LogH1 : Rat := ((21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273 : Rat) / 64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819)
def q11EdgeS003G010082F00LogH2 : Rat := ((12703939209098120408124142934737123867439836098532826469432669810490034559136 : Rat) / 63500053062711721359377387375915608727113236212470285042417457768327182280055)
def q11EdgeS003G010082F00LogH3 : Rat := ((2518995456515272689783609438876252949630013093249759 : Rat) / 17627030695683630071415330150914989582141376932695813)
def q11EdgeS003G010082F00LogH4 : Rat := ((55496993202877108738235444 : Rat) / 499296081480529285739113371)
def q11EdgeS003G010082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F00LogP1 : Rat := ((2183424016848060555625 : Rat) / 5043394762429588744839529)
def q11EdgeS003G010082F00LogP2 : Rat := ((4767340437348919825067064486006983719140625 : Rat) / 25435830729702207895260216667986997954027960941841)
def q11EdgeS003G010082F00LogP3 : Rat := ((10409125607398568297861602858208296706983427156734727385009765625 : Rat) / 128282935480225699715913913890738603489117648914081383924075672259246832889)
def q11EdgeS003G010082F00LogP4 : Rat := ((22727534845582190151748110566380259179766545965310422965850367527020535131988525390625 : Rat) / 646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281)
def q11EdgeS003G010082F00LogP5 : Rat := ((49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625 : Rat) / 3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649)
def q11EdgeS003G010082F00LogP6 : Rat := ((108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625 : Rat) / 16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321)
theorem q11EdgeS003G010082F00LogH6_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 6 0 = q11EdgeS003G010082F00LogH6 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082F00LogH5_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 5 1 = q11EdgeS003G010082F00LogH5 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2183424016848060555625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5043394762429588744839529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH6)) = q11EdgeS003G010082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 5 0 q11EdgeS003G010082F00LogH6 q11EdgeS003G010082F00LogH5 q11EdgeS003G010082F00LogH6_exact hBridge32
theorem q11EdgeS003G010082F00LogH4_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 4 2 = q11EdgeS003G010082F00LogH4 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH4 = N3.frac (55496993202877108738235444) (499296081480529285739113371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55477342386725476193234819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2183424016848060555625 : Int) * (1 : Int) * (55477342386725476193234819 : Int) = (2183424016848060555625 : Int) * 5043394762429588744839529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH5) = N3.frac (2183424016848060555625) (55477342386725476193234819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55477342386725476193234819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (499296081480529285739113371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55477342386725476193234819 + (2183424016848060555625 : Int) * 9) * (499296081480529285739113371 : Int) = (55496993202877108738235444 : Int) * 9 * 55477342386725476193234819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH5)) = N3.frac (55496993202877108738235444) (499296081480529285739113371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (499296081480529285739113371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (499296081480529285739113371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55496993202877108738235444 : Int) * 499296081480529285739113371 = (55496993202877108738235444 : Int) * 499296081480529285739113371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH5)) = q11EdgeS003G010082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 4 1 q11EdgeS003G010082F00LogH5 q11EdgeS003G010082F00LogH4 q11EdgeS003G010082F00LogH5_exact hBridge32
theorem q11EdgeS003G010082F00LogH3_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 3 3 = q11EdgeS003G010082F00LogH3 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH3 = N3.frac (2518995456515272689783609438876252949630013093249759) (17627030695683630071415330150914989582141376932695813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F00LogH4 = N3.frac (55496993202877108738235444) (499296081480529285739113371) := rfl
  have hInt19 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (499296081480529285739113371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2518147242240518581630761450130712797448768133242259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2183424016848060555625 : Int) * (55496993202877108738235444 : Int) * (2518147242240518581630761450130712797448768133242259 : Int) = (121173467822015450406855535077164597320708572500 : Int) * 5043394762429588744839529 * 499296081480529285739113371 := rfl
  have hBridge23 : ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH4) = N3.frac (121173467822015450406855535077164597320708572500) (2518147242240518581630761450130712797448768133242259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2518147242240518581630761450130712797448768133242259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17627030695683630071415330150914989582141376932695813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2518147242240518581630761450130712797448768133242259 + (121173467822015450406855535077164597320708572500 : Int) * 7) * (17627030695683630071415330150914989582141376932695813 : Int) = (2518995456515272689783609438876252949630013093249759 : Int) * 7 * 2518147242240518581630761450130712797448768133242259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH4)) = N3.frac (2518995456515272689783609438876252949630013093249759) (17627030695683630071415330150914989582141376932695813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17627030695683630071415330150914989582141376932695813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17627030695683630071415330150914989582141376932695813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2518995456515272689783609438876252949630013093249759 : Int) * 17627030695683630071415330150914989582141376932695813 = (2518995456515272689783609438876252949630013093249759 : Int) * 17627030695683630071415330150914989582141376932695813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH4)) = q11EdgeS003G010082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 3 2 q11EdgeS003G010082F00LogH4 q11EdgeS003G010082F00LogH3 q11EdgeS003G010082F00LogH4_exact hBridge32
theorem q11EdgeS003G010082F00LogH2_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 2 4 = q11EdgeS003G010082F00LogH2 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH2 = N3.frac (12703939209098120408124142934737123867439836098532826469432669810490034559136) (63500053062711721359377387375915608727113236212470285042417457768327182280055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F00LogH3 = N3.frac (2518995456515272689783609438876252949630013093249759) (17627030695683630071415330150914989582141376932695813) := rfl
  have hInt19 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17627030695683630071415330150914989582141376932695813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12700010612542344271875477475183121745422647242494057008483491553665436456011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2183424016848060555625 : Int) * (2518995456515272689783609438876252949630013093249759 : Int) * (12700010612542344271875477475183121745422647242494057008483491553665436456011 : Int) = (785719311155227249733091910800424403437771207753892189835651364919620625 : Int) * 5043394762429588744839529 * 17627030695683630071415330150914989582141376932695813 := rfl
  have hBridge23 : ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH3) = N3.frac (785719311155227249733091910800424403437771207753892189835651364919620625) (12700010612542344271875477475183121745422647242494057008483491553665436456011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12700010612542344271875477475183121745422647242494057008483491553665436456011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63500053062711721359377387375915608727113236212470285042417457768327182280055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12700010612542344271875477475183121745422647242494057008483491553665436456011 + (785719311155227249733091910800424403437771207753892189835651364919620625 : Int) * 5) * (63500053062711721359377387375915608727113236212470285042417457768327182280055 : Int) = (12703939209098120408124142934737123867439836098532826469432669810490034559136 : Int) * 5 * 12700010612542344271875477475183121745422647242494057008483491553665436456011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH3)) = N3.frac (12703939209098120408124142934737123867439836098532826469432669810490034559136) (63500053062711721359377387375915608727113236212470285042417457768327182280055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63500053062711721359377387375915608727113236212470285042417457768327182280055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63500053062711721359377387375915608727113236212470285042417457768327182280055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12703939209098120408124142934737123867439836098532826469432669810490034559136 : Int) * 63500053062711721359377387375915608727113236212470285042417457768327182280055 = (12703939209098120408124142934737123867439836098532826469432669810490034559136 : Int) * 63500053062711721359377387375915608727113236212470285042417457768327182280055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH3)) = q11EdgeS003G010082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 2 3 q11EdgeS003G010082F00LogH3 q11EdgeS003G010082F00LogH2 q11EdgeS003G010082F00LogH3_exact hBridge32
theorem q11EdgeS003G010082F00LogH1_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 1 5 = q11EdgeS003G010082F00LogH1 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH1 = N3.frac (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273) (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F00LogH2 = N3.frac (12703939209098120408124142934737123867439836098532826469432669810490034559136) (63500053062711721359377387375915608727113236212470285042417457768327182280055) := rfl
  have hInt19 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63500053062711721359377387375915608727113236212470285042417457768327182280055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2183424016848060555625 : Int) * (12703939209098120408124142934737123867439836098532826469432669810490034559136 : Int) * (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) = (5547617195544518308770390048315733864029004390595158385140092444438177444619771354384465615988000 : Int) * 5043394762429588744839529 * 63500053062711721359377387375915608727113236212470285042417457768327182280055 := rfl
  have hBridge23 : ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH2) = N3.frac (5547617195544518308770390048315733864029004390595158385140092444438177444619771354384465615988000) (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 + (5547617195544518308770390048315733864029004390595158385140092444438177444619771354384465615988000 : Int) * 3) * (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) = (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273 : Int) * 3 * 64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH2)) = N3.frac (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273) (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273 : Int) * 64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 = (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273 : Int) * 64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH2)) = q11EdgeS003G010082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 1 4 q11EdgeS003G010082F00LogH2 q11EdgeS003G010082F00LogH1 q11EdgeS003G010082F00LogH2_exact hBridge32
theorem q11EdgeS003G010082F00LogH0_exact : hsum (q11EdgeS003G010082F00LogY ^ 2) 0 6 = q11EdgeS003G010082F00LogH0 := by
  have hBridge1 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt2 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge6 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge8 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F00LogH0 = N3.frac (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876) (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F00LogH1 = N3.frac (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273) (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819) := rfl
  have hInt19 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2183424016848060555625 : Int) * (21355936619227628592464853905613377013484173254006090067247155379047810774190820250783973446503474273 : Int) * (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) = (46629064916706579114710505415924525273582631535189756350022663061859989461547783790900998882656335317993322973453272935625 : Int) * 5043394762429588744839529 * 64051167006096252222468250546695183838860432748846484726586045859810117790238601438288766942662458819 := rfl
  have hBridge23 : ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH1) = N3.frac (46629064916706579114710505415924525273582631535189756350022663061859989461547783790900998882656335317993322973453272935625) (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 + (46629064916706579114710505415924525273582631535189756350022663061859989461547783790900998882656335317993322973453272935625 : Int) * 1) * (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) = (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876 : Int) * 1 * 323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH1)) = N3.frac (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876) (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876 : Int) * 323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 = (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876 : Int) * 323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F00LogY ^ 2) * q11EdgeS003G010082F00LogH1)) = q11EdgeS003G010082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 0 5 q11EdgeS003G010082F00LogH1 q11EdgeS003G010082F00LogH0 q11EdgeS003G010082F00LogH1_exact hBridge32
theorem q11EdgeS003G010082F00LogP0_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F00LogP0 := by
  have hBridge1 : q11EdgeS003G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082F00LogP1_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F00LogP1 := by
  have hBridge1 : q11EdgeS003G010082F00LogP1 = N3.frac (2183424016848060555625) (5043394762429588744839529) := rfl
  have hBridge2 : q11EdgeS003G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt4 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge8 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge10 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2183424016848060555625 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 1 * 5043394762429588744839529 := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogP0 * (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2183424016848060555625 : Int) * 5043394762429588744839529 = (2183424016848060555625 : Int) * 5043394762429588744839529 := rfl
  have hBridge19 : (q11EdgeS003G010082F00LogP0 * (q11EdgeS003G010082F00LogY ^ 2)) = q11EdgeS003G010082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 0 q11EdgeS003G010082F00LogP0 q11EdgeS003G010082F00LogP1 q11EdgeS003G010082F00LogP0_exact hBridge19
theorem q11EdgeS003G010082F00LogP2_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F00LogP2 := by
  have hBridge1 : q11EdgeS003G010082F00LogP2 = N3.frac (4767340437348919825067064486006983719140625) (25435830729702207895260216667986997954027960941841) := rfl
  have hBridge2 : q11EdgeS003G010082F00LogP1 = N3.frac (2183424016848060555625) (5043394762429588744839529) := rfl
  have hBridge3 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt4 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge8 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge10 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge9.trans hBridge8
  have hInt11 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25435830729702207895260216667986997954027960941841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2183424016848060555625 : Int) * (2183424016848060555625 : Int) * (25435830729702207895260216667986997954027960941841 : Int) = (4767340437348919825067064486006983719140625 : Int) * 5043394762429588744839529 * 5043394762429588744839529 := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogP1 * (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (4767340437348919825067064486006983719140625) (25435830729702207895260216667986997954027960941841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25435830729702207895260216667986997954027960941841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25435830729702207895260216667986997954027960941841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4767340437348919825067064486006983719140625 : Int) * 25435830729702207895260216667986997954027960941841 = (4767340437348919825067064486006983719140625 : Int) * 25435830729702207895260216667986997954027960941841 := rfl
  have hBridge19 : (q11EdgeS003G010082F00LogP1 * (q11EdgeS003G010082F00LogY ^ 2)) = q11EdgeS003G010082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 1 q11EdgeS003G010082F00LogP1 q11EdgeS003G010082F00LogP2 q11EdgeS003G010082F00LogP1_exact hBridge19
theorem q11EdgeS003G010082F00LogP3_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F00LogP3 := by
  have hBridge1 : q11EdgeS003G010082F00LogP3 = N3.frac (10409125607398568297861602858208296706983427156734727385009765625) (128282935480225699715913913890738603489117648914081383924075672259246832889) := rfl
  have hBridge2 : q11EdgeS003G010082F00LogP2 = N3.frac (4767340437348919825067064486006983719140625) (25435830729702207895260216667986997954027960941841) := rfl
  have hBridge3 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt4 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge8 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge10 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge9.trans hBridge8
  have hInt11 : (25435830729702207895260216667986997954027960941841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128282935480225699715913913890738603489117648914081383924075672259246832889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4767340437348919825067064486006983719140625 : Int) * (2183424016848060555625 : Int) * (128282935480225699715913913890738603489117648914081383924075672259246832889 : Int) = (10409125607398568297861602858208296706983427156734727385009765625 : Int) * 25435830729702207895260216667986997954027960941841 * 5043394762429588744839529 := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogP2 * (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (10409125607398568297861602858208296706983427156734727385009765625) (128282935480225699715913913890738603489117648914081383924075672259246832889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128282935480225699715913913890738603489117648914081383924075672259246832889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128282935480225699715913913890738603489117648914081383924075672259246832889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10409125607398568297861602858208296706983427156734727385009765625 : Int) * 128282935480225699715913913890738603489117648914081383924075672259246832889 = (10409125607398568297861602858208296706983427156734727385009765625 : Int) * 128282935480225699715913913890738603489117648914081383924075672259246832889 := rfl
  have hBridge19 : (q11EdgeS003G010082F00LogP2 * (q11EdgeS003G010082F00LogY ^ 2)) = q11EdgeS003G010082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 2 q11EdgeS003G010082F00LogP2 q11EdgeS003G010082F00LogP3 q11EdgeS003G010082F00LogP2_exact hBridge19
theorem q11EdgeS003G010082F00LogP4_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F00LogP4 := by
  have hBridge1 : q11EdgeS003G010082F00LogP4 = N3.frac (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625) (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281) := rfl
  have hBridge2 : q11EdgeS003G010082F00LogP3 = N3.frac (10409125607398568297861602858208296706983427156734727385009765625) (128282935480225699715913913890738603489117648914081383924075672259246832889) := rfl
  have hBridge3 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt4 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge8 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge10 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge9.trans hBridge8
  have hInt11 : (128282935480225699715913913890738603489117648914081383924075672259246832889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10409125607398568297861602858208296706983427156734727385009765625 : Int) * (2183424016848060555625 : Int) * (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 : Int) = (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625 : Int) * 128282935480225699715913913890738603489117648914081383924075672259246832889 * 5043394762429588744839529 := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogP3 * (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625) (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625 : Int) * 646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 = (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625 : Int) * 646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 := rfl
  have hBridge19 : (q11EdgeS003G010082F00LogP3 * (q11EdgeS003G010082F00LogY ^ 2)) = q11EdgeS003G010082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 3 q11EdgeS003G010082F00LogP3 q11EdgeS003G010082F00LogP4 q11EdgeS003G010082F00LogP3_exact hBridge19
theorem q11EdgeS003G010082F00LogP5_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F00LogP5 := by
  have hBridge1 : q11EdgeS003G010082F00LogP5 = N3.frac (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625) (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649) := rfl
  have hBridge2 : q11EdgeS003G010082F00LogP4 = N3.frac (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625) (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281) := rfl
  have hBridge3 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt4 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge8 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge10 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge9.trans hBridge8
  have hInt11 : (646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22727534845582190151748110566380259179766545965310422965850367527020535131988525390625 : Int) * (2183424016848060555625 : Int) * (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 : Int) = (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625 : Int) * 646981484910063153762305561077729129685458916655014997238242887472829472628672741800896635784469281 * 5043394762429588744839529 := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogP4 * (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625) (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625 : Int) * 3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 = (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625 : Int) * 3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 := rfl
  have hBridge19 : (q11EdgeS003G010082F00LogP4 * (q11EdgeS003G010082F00LogY ^ 2)) = q11EdgeS003G010082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 4 q11EdgeS003G010082F00LogP4 q11EdgeS003G010082F00LogP5 q11EdgeS003G010082F00LogP4_exact hBridge19
theorem q11EdgeS003G010082F00LogP6_exact : (q11EdgeS003G010082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F00LogP6 := by
  have hBridge1 : q11EdgeS003G010082F00LogP6 = N3.frac (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625) (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321) := rfl
  have hBridge2 : q11EdgeS003G010082F00LogP5 = N3.frac (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625) (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649) := rfl
  have hBridge3 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hInt4 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge8 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge10 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge9.trans hBridge8
  have hInt11 : (3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49623845425595331308336489749953925793375113779051004127883899596945988417930968399135427803897857666015625 : Int) * (2183424016848060555625 : Int) * (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 : Int) = (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625 : Int) * 3262983032384330514810941162013378297452973776403911467687930857569431895987481437360731495682574614837146686874872775008649 * 5043394762429588744839529 := rfl
  have hBridge15 : (q11EdgeS003G010082F00LogP5 * (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625) (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625 : Int) * 16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 = (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625 : Int) * 16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 := rfl
  have hBridge19 : (q11EdgeS003G010082F00LogP5 * (q11EdgeS003G010082F00LogY ^ 2)) = q11EdgeS003G010082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00LogY ^ 2) 5 q11EdgeS003G010082F00LogP5 q11EdgeS003G010082F00LogP6 q11EdgeS003G010082F00LogP5_exact hBridge19
def q11EdgeS003G010082F00LogPositive : QI := ⟨((583032908717 : Rat) / 274877906944), ((1166065817435 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082F00LogPositive_exact : logPos q11EdgeS003G010082F00LogArgument q11EdgeS003G010082F00LogK = q11EdgeS003G010082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082F00LogArgument q11EdgeS003G010082F00LogK q11EdgeS003G010082F00LogDown q11EdgeS003G010082F00LogUp q11EdgeS003G010082F00LogY q11EdgeS003G010082F00LogH0 q11EdgeS003G010082F00LogP6 q11EdgeS003G010082F00LogPositive
    q11EdgeS003G010082F00LogDown_exact q11EdgeS003G010082F00LogUp_exact q11EdgeS003G010082F00LogY_exact q11EdgeS003G010082F00LogH0_exact q11EdgeS003G010082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00LogDown = N3.frac (1146238750701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F00LogUp = N3.frac (573119375351) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082F00LogY = N3.frac (46727122925) (2245750378477) := rfl
  have hBridge7 : q11EdgeS003G010082F00LogH0 = N3.frac (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876) (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251) := rfl
  have hBridge8 : q11EdgeS003G010082F00LogP6 = N3.frac (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625) (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1146238750701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146238750700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2245750378477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2245750378476 rfl
  have hInt15 : (0 : Int) * 2245750378477 ≤ (46727122925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46727122925 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G010082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46727122925 : Int) * (323081949270965427545397885544740375973117986495522425057455177562435617692222210082503319071457543204195515323585857998791876 : Int) * (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) = (15096689958433015666338988015884164135306600650504766317753808269637630970302772026940306981972493480220942220258917538501142491343357300 : Int) * 2245750378477 * 323035320206048720966283175039324451447844403863987235301105154899373757702760662298712418072574886868877522000612404725856251 := rfl
  have hBridge21 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0) = N3.frac (15096689958433015666338988015884164135306600650504766317753808269637630970302772026940306981972493480220942220258917538501142491343357300) (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15096689958433015666338988015884164135306600650504766317753808269637630970302772026940306981972493480220942220258917538501142491343357300 : Int) * (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) = (30193379916866031332677976031768328270613201301009532635507616539275261940605544053880613963944986960441884440517835077002284982686714600 : Int) * 1 * 725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) = N3.frac (30193379916866031332677976031768328270613201301009532635507616539275261940605544053880613963944986960441884440517835077002284982686714600) (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36957217009089002224282592509639500558635133698192803442276553422629463397238886515981378726858342382309312907721437830483536805798715193993676312568267304513117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46727122925 : Int) * (108349895910600613399978083994941038162545120748392198037246429685611979814246049923634718476929828511923913369238376617431640625 : Int) * (36957217009089002224282592509639500558635133698192803442276553422629463397238886515981378726858342382309312907721437830483536805798715193993676312568267304513117 : Int) = (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * 2245750378477 * 16456511535423749674588928830121555703314748202042457164801733523305695067157668744672552710419508048921369286923457296472977672757673178977092086321 := rfl
  have hBridge31 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) = N3.frac (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125) (36957217009089002224282592509639500558635133698192803442276553422629463397238886515981378726858342382309312907721437830483536805798715193993676312568267304513117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2245750378477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46727122925 : Int) * (46727122925 : Int) * (5043394762429588744839529 : Int) = (2183424016848060555625 : Int) * 2245750378477 * 2245750378477 := rfl
  have hBridge36 : (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) = N3.frac (2183424016848060555625) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G010082F00LogY ^ 2) = (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogY) := pow_two q11EdgeS003G010082F00LogY
  have hBridge38 : (q11EdgeS003G010082F00LogY ^ 2) = N3.frac (2183424016848060555625) (5043394762429588744839529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5043394762429588744839529 - (2183424016848060555625 : Int) * 1) * (5043394762429588744839529 : Int) = (5041211338412740684283904 : Int) * 1 * 5043394762429588744839529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2)) = N3.frac (5041211338412740684283904) (5043394762429588744839529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (36957217009089002224282592509639500558635133698192803442276553422629463397238886515981378726858342382309312907721437830483536805798715193993676312568267304513117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5043394762429588744839529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36941217215494689639222810217094456696549647838560634626408623533910888543357605148502655334386228773959735465443152506482343851646241402343051132399683991764992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5041211338412740684283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * 5043394762429588744839529 * (36941217215494689639222810217094456696549647838560634626408623533910888543357605148502655334386228773959735465443152506482343851646241402343051132399683991764992 : Int) = (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * 36957217009089002224282592509639500558635133698192803442276553422629463397238886515981378726858342382309312907721437830483536805798715193993676312568267304513117 * (5041211338412740684283904 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))) = N3.frac (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125) (36941217215494689639222810217094456696549647838560634626408623533910888543357605148502655334386228773959735465443152506482343851646241402343051132399683991764992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36941217215494689639222810217094456696549647838560634626408623533910888543357605148502655334386228773959735465443152506482343851646241402343051132399683991764992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) = (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * 1 * 36941217215494689639222810217094456696549647838560634626408623533910888543357605148502655334386228773959735465443152506482343851646241402343051132399683991764992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2)))) = N3.frac (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125) (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G010082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G010082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G010082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G010082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((573119375351 : Int) * 1099511627776 - (1146238750701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G010082F00LogUp - q11EdgeS003G010082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1146238750701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1146238750701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1146238750701 : Int) = (1 : Int) * 1099511627776 * (1146238750701 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G010082F00LogUp - q11EdgeS003G010082F00LogDown) / q11EdgeS003G010082F00LogDown) = N3.frac (1) (1146238750701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30193379916866031332677976031768328270613201301009532635507616539275261940605544053880613963944986960441884440517835077002284982686714600 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 - (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * 725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727) * (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) = (768743480716709953879233246927074500254763045404126011203119075263508280922171784339909189442726122897069666045253956811592865667250014969788180866294208352675 : Int) * 725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) = N3.frac (768743480716709953879233246927074500254763045404126011203119075263508280922171784339909189442726122897069666045253956811592865667250014969788180866294208352675) (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G010082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((768743480716709953879233246927074500254763045404126011203119075263508280922171784339909189442726122897069666045253956811592865667250014969788180866294208352675 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) * (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 : Int) = (18681189689529274250239928923864789499829223626059877915172188377514767544205341392026289126011386272594044436979325205480764970018820086863493151037382711741607699874231905023 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogK : Rat) * L2.lo)) = N3.frac (18681189689529274250239928923864789499829223626059877915172188377514767544205341392026289126011386272594044436979325205480764970018820086863493151037382711741607699874231905023) (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30193379916866031332677976031768328270613201301009532635507616539275261940605544053880613963944986960441884440517835077002284982686714600 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 + (5062878905125589672921178123137584968348361988069090233797357648436960084632893840977366353069268873475838528251452537830173969268798828125 : Int) * 725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727) * (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) = (768743480716709953889359004737325679600605401650401181139815799239646461389766499636783109611991910579024398751392494558544542723752920045448528804831806008925 : Int) * 725456692614172800734732205500520126197396980603355774907753756671644327211256451425080597716264907039707152505033202138872779111146309727 * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) = N3.frac (768743480716709953889359004737325679600605401650401181139815799239646461389766499636783109611991910579024398751392494558544542723752920045448528804831806008925) (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1146238750701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((768743480716709953889359004737325679600605401650401181139815799239646461389766499636783109611991910579024398751392494558544542723752920045448528804831806008925 : Int) * 1146238750701 + (1 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) * (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) = (768743480732824056292938851461842655278369592049794088114305965031098465212833543559097553077377200334721478673211761886163915089745599927595465561058659184221 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 * 1146238750701 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogUp - q11EdgeS003G010082F00LogDown) / q11EdgeS003G010082F00LogDown)) = N3.frac (768743480732824056292938851461842655278369592049794088114305965031098465212833543559097553077377200334721478673211761886163915089745599927595465561058659184221) (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G010082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((768743480732824056292938851461842655278369592049794088114305965031098465212833543559097553077377200334721478673211761886163915089745599927595465561058659184221 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496) * (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 : Int) = (18681189689536958053068296839189005479158542989640252519376371651557579479739949610467324728795394053222442281117249947338060317528519104253520578935901184858988117077467305217 : Int) * 18470608607747344819611405108547228348274823919280317313204311766955444271678802574251327667193114386979867732721576253241171925823120701171525566199841995882496 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogUp - q11EdgeS003G010082F00LogDown) / q11EdgeS003G010082F00LogDown)) + ((q11EdgeS003G010082F00LogK : Rat) * L2.hi)) = N3.frac (18681189689536958053068296839189005479158542989640252519376371651557579479739949610467324728795394053222442281117249947338060317528519104253520578935901184858988117077467305217) (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2332131634868 : Int) * 8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 ≤ (18681189689529274250239928923864789499829223626059877915172188377514767544205341392026289126011386272594044436979325205480764970018820086863493151037382711741607699874231905023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1547898640701089726081295550020017470537255392462872065341550217643797719652878468854731708361740645846683248413595335125501028345678704488889520754823531931992369552160718848 rfl
  have hInt114 : (18681189689529274250239928923864789499829223626059877915172188377514767544205341392026289126011386272594044436979325205480764970018820086863493151037382711741607699874231905023 : Int) * 1099511627776 < ((2332131634868 : Int)+1) * 8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7259573878099333333196908942809891066504801606400499456228804132901820467144646257179112127084194788008310444328550323959377857792818028781529393181716116068007630447839281151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogK : Rat) * L2.lo))) = N3.frac (2332131634868) 1099511627776 := root129_rdn_cert (2332131634868 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2332131634870 : Int)-1) * 8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 < (18681189689536958053068296839189005479158542989640252519376371651557579479739949610467324728795394053222442281117249947338060317528519104253520578935901184858988117077467305217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188856677229305994343537280560011145909250869992785255216435418996438573385790435034640092694638991010461929770858717221376700543970289204991922915323520087340650563886907391 rfl
  have hInt118 : (18681189689536958053068296839189005479158542989640252519376371651557579479739949610467324728795394053222442281117249947338060317528519104253520578935901184858988117077467305217 : Int) * 1099511627776 ≤ (2332131634870 : Int) * 8807472518800423059278204492829908537042056998863371521570354350545618186797524726033843835445935433854993692742145659084878886138496733270418913936539648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7618615841571117064934667212269897391132806128870586266353918931549179613411734290999203742751296442844531762971286941863502185594526444065426991021216127912659349436113092608 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogUp - q11EdgeS003G010082F00LogDown) / q11EdgeS003G010082F00LogDown)) + ((q11EdgeS003G010082F00LogK : Rat) * L2.hi))) = N3.frac (2332131634870) 1099511627776 := root129_rup_cert (2332131634870 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G010082F00LogPositive.lo = N3.frac (583032908717) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G010082F00LogPositive.hi = N3.frac (1166065817435) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2332131634868 : Int) * 274877906944 = (583032908717 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogK : Rat) * L2.lo))) = q11EdgeS003G010082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2332131634870 : Int) * 549755813888 = (1166065817435 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082F00LogY * q11EdgeS003G010082F00LogP6) / ((1 : Rat) - (q11EdgeS003G010082F00LogY ^ 2))))) + ((q11EdgeS003G010082F00LogUp - q11EdgeS003G010082F00LogDown) / q11EdgeS003G010082F00LogDown)) + ((q11EdgeS003G010082F00LogK : Rat) * L2.hi))) = q11EdgeS003G010082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G010082F00LogValue : QI := ⟨((583032908717 : Rat) / 274877906944), ((1166065817435 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082F00LogValue_exact : logI q11EdgeS003G010082F00LogArgument = q11EdgeS003G010082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082F00LogArgument q11EdgeS003G010082F00LogK q11EdgeS003G010082F00LogPositive q11EdgeS003G010082F00LogValue q11EdgeS003G010082F00LogK_exact q11EdgeS003G010082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00LogArgument = N3.frac (832941304597261961359005079371698340628681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (832941304597261961359005079371698340628681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 832941304597261961359005079371698340628680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F00LogPositive.lo = N3.frac (583032908717) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G010082F00LogPositive.hi = N3.frac (1166065817435) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G010082F00LogValue.lo = N3.frac (583032908717) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G010082F00LogValue.hi = N3.frac (1166065817435) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (583032908717 : Int) * 274877906944 = (583032908717 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G010082F00LogPositive.lo = q11EdgeS003G010082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1166065817435 : Int) * 549755813888 = (1166065817435 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G010082F00LogPositive.hi = q11EdgeS003G010082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082F00AtanMagnitude : Rat := ((129926263317681915387 : Rat) / 10861318287500000000)
def q11EdgeS003G010082F00AtanReduced : Rat := ((10861318287500000000 : Rat) / 129926263317681915387)
def q11EdgeS003G010082F00AtanRatio : Rat := ((10861318287500000000 : Rat) / 129926263317681915387)
def q11EdgeS003G010082F00AtanDown : Rat := ((91914794169 : Rat) / 1099511627776)
def q11EdgeS003G010082F00AtanUp : Rat := ((45957397085 : Rat) / 549755813888)
def q11EdgeS003G010082F00AtanIndex : Nat := 0
theorem q11EdgeS003G010082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082F00AtanArgument = q11EdgeS003G010082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082F00AtanArgument = N3.frac (129926263317681915387) (10861318287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10861318287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10861318287499999999 rfl
  have hInt5 : (0 : Int) * 10861318287500000000 ≤ (129926263317681915387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129926263317681915387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082F00AtanMagnitude = N3.frac (129926263317681915387) (10861318287500000000) := rfl
  have hInt8 : (10861318287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10861318287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129926263317681915387 : Int) * 10861318287500000000 = (129926263317681915387 : Int) * 10861318287500000000 := rfl
  have hBridge11 : q11EdgeS003G010082F00AtanArgument = q11EdgeS003G010082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082F00AtanMagnitude = q11EdgeS003G010082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G010082F00AtanMagnitude = N3.frac (129926263317681915387) (10861318287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10861318287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10861318287499999999 rfl
  have hInt5 : (1 : Int) * 10861318287500000000 < (129926263317681915387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119064945030181915386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10861318287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10861318287500000000 * (129926263317681915387 : Int) = (10861318287500000000 : Int) * 1 * (129926263317681915387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082F00AtanMagnitude) = N3.frac (10861318287500000000) (129926263317681915387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082F00AtanReduced = N3.frac (10861318287500000000) (129926263317681915387) := rfl
  have hInt14 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10861318287500000000 : Int) * 129926263317681915387 = (10861318287500000000 : Int) * 129926263317681915387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082F00AtanMagnitude) = q11EdgeS003G010082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082F00AtanIndex_exact : atIdx q11EdgeS003G010082F00AtanReduced = q11EdgeS003G010082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G010082F00AtanReduced = N3.frac (10861318287500000000) (129926263317681915387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129926263317681915387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129926263317681915386 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10861318287500000000 : Int) * 8 < (1 : Int) * 129926263317681915387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43035717017681915386 rfl
  have hBridge13 : q11EdgeS003G010082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082F00AtanIndex]
theorem q11EdgeS003G010082F00AtanRatio_exact : (q11EdgeS003G010082F00AtanReduced - (q11EdgeS003G010082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082F00AtanReduced * ((q11EdgeS003G010082F00AtanIndex : Rat) / 4)) = q11EdgeS003G010082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G010082F00AtanReduced = N3.frac (10861318287500000000) (129926263317681915387) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10861318287500000000 : Int) * 1 - (0 : Int) * 129926263317681915387) * (129926263317681915387 : Int) = (10861318287500000000 : Int) * 129926263317681915387 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082F00AtanReduced - ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10861318287500000000) (129926263317681915387) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10861318287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129926263317681915387 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082F00AtanReduced * ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082F00AtanReduced * ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10861318287500000000 : Int) * 1 * (129926263317681915387 : Int) = (10861318287500000000 : Int) * 129926263317681915387 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F00AtanReduced - ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F00AtanReduced * ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10861318287500000000) (129926263317681915387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082F00AtanRatio = N3.frac (10861318287500000000) (129926263317681915387) := rfl
  have hInt35 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129926263317681915387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10861318287500000000 : Int) * 129926263317681915387 = (10861318287500000000 : Int) * 129926263317681915387 := rfl
  have hBridge38 : ((q11EdgeS003G010082F00AtanReduced - ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F00AtanReduced * ((q11EdgeS003G010082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082F00AtanDown_exact : rdn q11EdgeS003G010082F00AtanRatio = q11EdgeS003G010082F00AtanDown := by
  have hBridge1 : q11EdgeS003G010082F00AtanRatio = N3.frac (10861318287500000000) (129926263317681915387) := rfl
  have hInt2 : 0 < (129926263317681915387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91914794169 : Int) * 129926263317681915387 ≤ (10861318287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90333442590221021597 rfl
  have hInt4 : (10861318287500000000 : Int) * 1099511627776 < ((91914794169 : Int)+1) * 129926263317681915387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39592820727460893789 rfl
  have hBridge5 : (rdn q11EdgeS003G010082F00AtanRatio) = N3.frac (91914794169) 1099511627776 := root129_rdn_cert (91914794169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91914794169 : Int) * 1099511627776 = (91914794169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082F00AtanRatio) = q11EdgeS003G010082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082F00AtanUp_exact : rup q11EdgeS003G010082F00AtanRatio = q11EdgeS003G010082F00AtanUp := by
  have hBridge1 : q11EdgeS003G010082F00AtanRatio = N3.frac (10861318287500000000) (129926263317681915387) := rfl
  have hInt2 : 0 < (129926263317681915387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91914794170 : Int)-1) * 129926263317681915387 < (10861318287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90333442590221021596 rfl
  have hInt4 : (10861318287500000000 : Int) * 1099511627776 ≤ (91914794170 : Int) * 129926263317681915387 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39592820727460893790 rfl
  have hBridge5 : (rup q11EdgeS003G010082F00AtanRatio) = N3.frac (91914794170) 1099511627776 := root129_rup_cert (91914794170 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F00AtanUp = N3.frac (45957397085) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91914794170 : Int) * 549755813888 = (45957397085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082F00AtanRatio) = q11EdgeS003G010082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082F00AtanH0 : Rat := ((90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G010082F00AtanH1 : Rat := ((74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G010082F00AtanH2 : Rat := ((12306526856106975679571620317417312218118333180603431549410380895930912807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G010082F00AtanH3 : Rat := ((1453603299020434559527175007758764848539665015125 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G010082F00AtanH4 : Rat := ((1202013550116068563105717 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G010082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F00AtanP1 : Rat := ((8448329387129636400561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082F00AtanP2 : Rat := ((71374269433438217793985604768564412041114721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082F00AtanP3 : Rat := ((602993337939424639219856831950617131685771597482897426572509758481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082F00AtanP4 : Rat := ((5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082F00AtanP5 : Rat := ((43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082F00AtanP6 : Rat := ((363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082F00AtanH6_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 6 0 = q11EdgeS003G010082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082F00AtanH5_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 5 1 = q11EdgeS003G010082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8448329387129636400561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH6)) = q11EdgeS003G010082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F00AtanDown ^ 2) 5 0 q11EdgeS003G010082F00AtanH6 q11EdgeS003G010082F00AtanH5 q11EdgeS003G010082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6318a6ed086fabd5 : q11EdgeS003G010082F00AtanH4 = N3.frac (1202013550116068563105717) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanH4_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 4 2 = q11EdgeS003G010082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH4 = N3.frac (1202013550116068563105717) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6318a6ed086fabd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8448329387129636400561 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-768029944284512400051 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH5) = N3.frac (-768029944284512400051) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-768029944284512400051 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202013550116068563105717 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH5)) = N3.frac (1202013550116068563105717) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202013550116068563105717 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202013550116068563105717 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH5)) = q11EdgeS003G010082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F00AtanDown ^ 2) 4 1 q11EdgeS003G010082F00AtanH5 q11EdgeS003G010082F00AtanH4 q11EdgeS003G010082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_69ac8888eb4b9fda : q11EdgeS003G010082F00AtanH3 = N3.frac (1453603299020434559527175007758764848539665015125) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanH3_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 3 3 = q11EdgeS003G010082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH3 = N3.frac (1453603299020434559527175007758764848539665015125) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69ac8888eb4b9fda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F00AtanH4 = N3.frac (1202013550116068563105717) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6318a6ed086fabd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8448329387129636400561 : Int) * (1202013550116068563105717 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1128334044352622668072832136788310159466789693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH4) = N3.frac (-1128334044352622668072832136788310159466789693) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1128334044352622668072832136788310159466789693 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1453603299020434559527175007758764848539665015125 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH4)) = N3.frac (1453603299020434559527175007758764848539665015125) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1453603299020434559527175007758764848539665015125 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1453603299020434559527175007758764848539665015125 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH4)) = q11EdgeS003G010082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F00AtanDown ^ 2) 3 2 q11EdgeS003G010082F00AtanH4 q11EdgeS003G010082F00AtanH3 q11EdgeS003G010082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0f0a1d6f095e7bbe : q11EdgeS003G010082F00AtanH2 = N3.frac (12306526856106975679571620317417312218118333180603431549410380895930912807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanH2_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 2 4 = q11EdgeS003G010082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH2 = N3.frac (12306526856106975679571620317417312218118333180603431549410380895930912807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f0a1d6f095e7bbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F00AtanH3 = N3.frac (1453603299020434559527175007758764848539665015125) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69ac8888eb4b9fda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8448329387129636400561 : Int) * (1453603299020434559527175007758764848539665015125 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-12280519468342925502292437556623478534810819505180231488172502623485125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH3) = N3.frac (-12280519468342925502292437556623478534810819505180231488172502623485125) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-12280519468342925502292437556623478534810819505180231488172502623485125 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12306526856106975679571620317417312218118333180603431549410380895930912807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH3)) = N3.frac (12306526856106975679571620317417312218118333180603431549410380895930912807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12306526856106975679571620317417312218118333180603431549410380895930912807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12306526856106975679571620317417312218118333180603431549410380895930912807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH3)) = q11EdgeS003G010082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F00AtanDown ^ 2) 2 3 q11EdgeS003G010082F00AtanH3 q11EdgeS003G010082F00AtanH2 q11EdgeS003G010082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0aea6b885091b480 : q11EdgeS003G010082F00AtanH1 = N3.frac (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanH1_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 1 5 = q11EdgeS003G010082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH1 = N3.frac (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0aea6b885091b480
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F00AtanH2 = N3.frac (12306526856106975679571620317417312218118333180603431549410380895930912807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f0a1d6f095e7bbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-8448329387129636400561 : Int) * (12306526856106975679571620317417312218118333180603431549410380895930912807 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-103969592491948656894452203407106178511239784704853136793825027053987028390309241176630616884727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH2) = N3.frac (-103969592491948656894452203407106178511239784704853136793825027053987028390309241176630616884727) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-103969592491948656894452203407106178511239784704853136793825027053987028390309241176630616884727 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH2)) = N3.frac (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH2)) = q11EdgeS003G010082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F00AtanDown ^ 2) 1 4 q11EdgeS003G010082F00AtanH2 q11EdgeS003G010082F00AtanH1 q11EdgeS003G010082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_07cbda8525afcbcb : q11EdgeS003G010082F00AtanH0 = N3.frac (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanH0_exact : hsum (-q11EdgeS003G010082F00AtanDown ^ 2) 0 6 = q11EdgeS003G010082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge8 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (-8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F00AtanH0 = N3.frac (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07cbda8525afcbcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F00AtanH1 = N3.frac (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0aea6b885091b480
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-8448329387129636400561 : Int) * (74447637479756006913142403105713005475560938928368287537764981192615729317151491527273781192125979 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-209652721174198804849073962304844421817173244087727698579749657439484366301697651060618666467731354315593461504272758073 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH1) = N3.frac (-209652721174198804849073962304844421817173244087727698579749657439484366301697651060618666467731354315593461504272758073) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-209652721174198804849073962304844421817173244087727698579749657439484366301697651060618666467731354315593461504272758073 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH1)) = N3.frac (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F00AtanDown ^ 2)) * q11EdgeS003G010082F00AtanH1)) = q11EdgeS003G010082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F00AtanDown ^ 2) 0 5 q11EdgeS003G010082F00AtanH1 q11EdgeS003G010082F00AtanH0 q11EdgeS003G010082F00AtanH1_exact hBridge33
theorem q11EdgeS003G010082F00AtanP0_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b85e40c9f254be8c : q11EdgeS003G010082F00AtanP1 = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanP1_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP1 = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b85e40c9f254be8c
  have hBridge2 : q11EdgeS003G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge10 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8448329387129636400561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00AtanP0 * (q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8448329387129636400561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8448329387129636400561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F00AtanP0 * (q11EdgeS003G010082F00AtanDown ^ 2)) = q11EdgeS003G010082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00AtanDown ^ 2) 0 q11EdgeS003G010082F00AtanP0 q11EdgeS003G010082F00AtanP1 q11EdgeS003G010082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1a5142dc3cf2a0c : q11EdgeS003G010082F00AtanP2 = N3.frac (71374269433438217793985604768564412041114721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanP2_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP2 = N3.frac (71374269433438217793985604768564412041114721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1a5142dc3cf2a0c
  have hBridge2 : q11EdgeS003G010082F00AtanP1 = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b85e40c9f254be8c
  have hBridge3 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge10 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8448329387129636400561 : Int) * (8448329387129636400561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71374269433438217793985604768564412041114721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00AtanP1 * (q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (71374269433438217793985604768564412041114721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71374269433438217793985604768564412041114721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71374269433438217793985604768564412041114721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F00AtanP1 * (q11EdgeS003G010082F00AtanDown ^ 2)) = q11EdgeS003G010082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00AtanDown ^ 2) 1 q11EdgeS003G010082F00AtanP1 q11EdgeS003G010082F00AtanP2 q11EdgeS003G010082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_53eae1460d73bc8c : q11EdgeS003G010082F00AtanP3 = N3.frac (602993337939424639219856831950617131685771597482897426572509758481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanP3_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP3 = N3.frac (602993337939424639219856831950617131685771597482897426572509758481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53eae1460d73bc8c
  have hBridge2 : q11EdgeS003G010082F00AtanP2 = N3.frac (71374269433438217793985604768564412041114721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1a5142dc3cf2a0c
  have hBridge3 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge10 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71374269433438217793985604768564412041114721 : Int) * (8448329387129636400561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (602993337939424639219856831950617131685771597482897426572509758481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00AtanP2 * (q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (602993337939424639219856831950617131685771597482897426572509758481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602993337939424639219856831950617131685771597482897426572509758481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (602993337939424639219856831950617131685771597482897426572509758481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F00AtanP2 * (q11EdgeS003G010082F00AtanDown ^ 2)) = q11EdgeS003G010082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00AtanDown ^ 2) 2 q11EdgeS003G010082F00AtanP2 q11EdgeS003G010082F00AtanP3 q11EdgeS003G010082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f5d0e5e29dfcb7a : q11EdgeS003G010082F00AtanP4 = N3.frac (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanP4_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP4 = N3.frac (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f5d0e5e29dfcb7a
  have hBridge2 : q11EdgeS003G010082F00AtanP3 = N3.frac (602993337939424639219856831950617131685771597482897426572509758481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53eae1460d73bc8c
  have hBridge3 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge10 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602993337939424639219856831950617131685771597482897426572509758481 : Int) * (8448329387129636400561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00AtanP3 * (q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F00AtanP3 * (q11EdgeS003G010082F00AtanDown ^ 2)) = q11EdgeS003G010082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00AtanDown ^ 2) 3 q11EdgeS003G010082F00AtanP3 q11EdgeS003G010082F00AtanP4 q11EdgeS003G010082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c87fd510afac2020 : q11EdgeS003G010082F00AtanP5 = N3.frac (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanP5_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP5 = N3.frac (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c87fd510afac2020
  have hBridge2 : q11EdgeS003G010082F00AtanP4 = N3.frac (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f5d0e5e29dfcb7a
  have hBridge3 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge10 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5094286337157033091285718918184897517218375702239063130814858629057334741508524282907841 : Int) * (8448329387129636400561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00AtanP4 * (q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F00AtanP4 * (q11EdgeS003G010082F00AtanDown ^ 2)) = q11EdgeS003G010082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00AtanDown ^ 2) 4 q11EdgeS003G010082F00AtanP4 q11EdgeS003G010082F00AtanP5 q11EdgeS003G010082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_390c281d4e4d4cd3 : q11EdgeS003G010082F00AtanP6 = N3.frac (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanP6_exact : (q11EdgeS003G010082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G010082F00AtanP6 = N3.frac (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_390c281d4e4d4cd3
  have hBridge2 : q11EdgeS003G010082F00AtanP5 = N3.frac (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c87fd510afac2020
  have hBridge3 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91914794169 : Int) * (91914794169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8448329387129636400561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F00AtanDown ^ 2) = (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanDown) := pow_two q11EdgeS003G010082F00AtanDown
  have hBridge10 : (q11EdgeS003G010082F00AtanDown ^ 2) = N3.frac (8448329387129636400561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43038208968656757643016711389703565930476014903235894494456648264723294960149578370678675380358503161723698801 : Int) * (8448329387129636400561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F00AtanP5 * (q11EdgeS003G010082F00AtanDown ^ 2)) = N3.frac (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F00AtanP5 * (q11EdgeS003G010082F00AtanDown ^ 2)) = q11EdgeS003G010082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F00AtanDown ^ 2) 5 q11EdgeS003G010082F00AtanP5 q11EdgeS003G010082F00AtanP6 q11EdgeS003G010082F00AtanP5_exact hBridge19
def q11EdgeS003G010082F00AtanSeries : QI := ⟨((130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Rat) / (455 * 2 ^ 520)), ((130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G010082F00AtanShifted : QI := ⟨((130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Rat) / (455 * 2 ^ 520)), ((130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G010082F00AtanPositive : QI := ⟨((44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993 : Rat) / (8678436279296875 * 2 ^ 520)), ((44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS003G010082F00AtanValue : QI := ⟨((1635407247921 : Rat) / 1099511627776), ((1635407247923 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_89d5d1cd0672c8c5 : q11EdgeS003G010082F00AtanSeries.lo = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fe0bb6987c9c711 : q11EdgeS003G010082F00AtanSeries.hi = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanSeries_exact : atser q11EdgeS003G010082F00AtanRatio = q11EdgeS003G010082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082F00AtanRatio q11EdgeS003G010082F00AtanDown q11EdgeS003G010082F00AtanUp q11EdgeS003G010082F00AtanH0 q11EdgeS003G010082F00AtanP6 q11EdgeS003G010082F00AtanSeries
    q11EdgeS003G010082F00AtanDown_exact q11EdgeS003G010082F00AtanUp_exact q11EdgeS003G010082F00AtanH0_exact q11EdgeS003G010082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00AtanDown = N3.frac (91914794169) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F00AtanUp = N3.frac (45957397085) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082F00AtanH0 = N3.frac (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07cbda8525afcbcb
  have hBridge7 : q11EdgeS003G010082F00AtanP6 = N3.frac (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_390c281d4e4d4cd3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91914794169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91914794169 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (91914794169 : Int) * (90169093011867601833108097057800571179722529504935095250493327821483182404287744160976968698337092745941017557541889510087 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (8287873624591226896769777830595013995834829805978138749653503722419467886985190547605529679857209732321031639015877887914986854282703 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanH0) = N3.frac (8287873624591226896769777830595013995834829805978138749653503722419467886985190547605529679857209732321031639015877887914986854282703) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91914794169 : Int) * (363600965599329166008923748293659857911265058049671030196148504206140884883795831495945935624252707355551782102480563367972951427361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) = N3.frac (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) / (13 : Rat)) = N3.frac (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((8287873624591226896769777830595013995834829805978138749653503722419467886985190547605529679857209732321031639015877887914986854282703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanH0) - ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) / (13 : Rat))) = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((8287873624591226896769777830595013995834829805978138749653503722419467886985190547605529679857209732321031639015877887914986854282703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (33420307912711990018188657541627710807611714077037349318641173460664670179909617335370078030855312121026534351370639046290395237205321069858009 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130252517388129583461246623616610042578078511855805440041079715619921173393997046427259053003430771942260790400525671161793818371830459093330711420671877988779 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanH0) + ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) / (13 : Rat))) = N3.frac (130252517388129583461246623616610042578078511855805440041079715619921173393997046427259053003430771942260790400525671161793818371830459093330711420671877988779) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45957397085 : Int) * 1099511627776 - (91914794169 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G010082F00AtanUp - q11EdgeS003G010082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((130252517388129583461246623616610042578078511855805440041079715619921173393997046427259053003430771942260790400525671161793818371830459093330711420671877988779 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanH0) + ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F00AtanUp - q11EdgeS003G010082F00AtanDown)) = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082F00AtanSeries.lo = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89d5d1cd0672c8c5
  have hBridge52 : q11EdgeS003G010082F00AtanSeries.hi = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe0bb6987c9c711
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanH0) - ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) / (13 : Rat))) = q11EdgeS003G010082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanH0) + ((q11EdgeS003G010082F00AtanDown * q11EdgeS003G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F00AtanUp - q11EdgeS003G010082F00AtanDown)) = q11EdgeS003G010082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a75ba0b020f6f644 : q11EdgeS003G010082F00AtanShifted.lo = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b16dff54af2c7bd3 : q11EdgeS003G010082F00AtanShifted.hi = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanShifted_exact : atanS q11EdgeS003G010082F00AtanReduced = q11EdgeS003G010082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082F00AtanReduced q11EdgeS003G010082F00AtanRatio q11EdgeS003G010082F00AtanIndex q11EdgeS003G010082F00AtanSeries q11EdgeS003G010082F00AtanShifted
    q11EdgeS003G010082F00AtanIndex_exact q11EdgeS003G010082F00AtanRatio_exact q11EdgeS003G010082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00AtanSeries.lo = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89d5d1cd0672c8c5
  have hBridge5 : q11EdgeS003G010082F00AtanSeries.hi = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fe0bb6987c9c711
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082F00AtanSeries.lo) = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082F00AtanSeries.hi) = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082F00AtanShifted.lo = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a75ba0b020f6f644
  have hBridge17 : q11EdgeS003G010082F00AtanShifted.hi = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b16dff54af2c7bd3
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082F00AtanSeries.lo) = q11EdgeS003G010082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082F00AtanSeries.hi) = q11EdgeS003G010082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ca69c5a46fd5ec14 : q11EdgeS003G010082F00AtanPositive.lo = N3.frac (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71d0e31b85fcf2a5 : q11EdgeS003G010082F00AtanPositive.hi = N3.frac (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F00AtanPositive_exact : atanP q11EdgeS003G010082F00AtanMagnitude = q11EdgeS003G010082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082F00AtanMagnitude q11EdgeS003G010082F00AtanReduced q11EdgeS003G010082F00AtanShifted q11EdgeS003G010082F00AtanPositive
    q11EdgeS003G010082F00AtanReduced_exact q11EdgeS003G010082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00AtanMagnitude = N3.frac (129926263317681915387) (10861318287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10861318287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10861318287499999999 rfl
  have hInt7 : (1 : Int) * 10861318287500000000 < (129926263317681915387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119064945030181915386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082F00AtanShifted.lo = N3.frac (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a75ba0b020f6f644
  have hBridge24 : q11EdgeS003G010082F00AtanShifted.hi = N3.frac (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b16dff54af2c7bd3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (130252517389549979051640400081888669317634402524921052195992277493562089810626590568422046360585511219154679247403392415454058385247887922264787590486240018859 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F00AtanShifted.hi) = N3.frac (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (130252517388127244039692733777308769372050597916048907221094323005468868511854799900346459330217296036798630528677199304389222427097218765664107048196987928149 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F00AtanShifted.lo) = N3.frac (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082F00AtanPositive.lo = N3.frac (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca69c5a46fd5ec14
  have hBridge46 : q11EdgeS003G010082F00AtanPositive.hi = N3.frac (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71d0e31b85fcf2a5
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F00AtanShifted.hi) = q11EdgeS003G010082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F00AtanShifted.lo) = q11EdgeS003G010082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082F00AtanValue_exact : atanI q11EdgeS003G010082F00AtanArgument = q11EdgeS003G010082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082F00AtanArgument q11EdgeS003G010082F00AtanMagnitude q11EdgeS003G010082F00AtanPositive q11EdgeS003G010082F00AtanValue
    q11EdgeS003G010082F00AtanMagnitude_exact q11EdgeS003G010082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00AtanArgument = N3.frac (129926263317681915387) (10861318287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10861318287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10861318287499999999 rfl
  have hInt7 : (0 : Int) * 10861318287500000000 ≤ (129926263317681915387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129926263317681915387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F00AtanPositive.lo = N3.frac (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca69c5a46fd5ec14
  have hBridge10 : q11EdgeS003G010082F00AtanPositive.hi = N3.frac (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71d0e31b85fcf2a5
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1635407247921 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107386754829887749788120930810684201391529881315281835879125589617966188262804272442956178909138841013091381110810388606060489888835078533282077677896982627401502522605568 rfl
  have hInt13 : (44306282872104932296121184206725400339239595119023111912936231235131931335644142985986157294467117845945382002528472325125232526636508886247072022679713022797506974332124993 : Int) * 1099511627776 < ((1635407247921 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29680467777025003267331905310320468083779912737676607748418825860056851359019734176994801661256588989059977444449986257577816544678721998252007523385424617372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS003G010082F00AtanPositive.lo) = N3.frac (1635407247921) 1099511627776 := root129_rdn_cert (1635407247921 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1635407247923 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156448144496181713863906330792803627044192709152317863907691916429234915411688678554988879440014810862383108365563482558265268840362892397880990661064535210893466849509375 rfl
  have hInt17 : (44306282872132068813069052051173079258008968378907511894616947504472565323108246548396495551331342259657796940691821432244821579072545542295234612775975568822722179661660351 : Int) * 1099511627776 ≤ (1635407247923 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29631406387358709303256119910338348658127249909839571720390259533245582631870849770882768960725713019210685717195233163625611765727194184387408610402257064789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS003G010082F00AtanPositive.hi) = N3.frac (1635407247923) 1099511627776 := root129_rup_cert (1635407247923 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082F00AtanValue.lo = N3.frac (1635407247921) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082F00AtanValue.hi = N3.frac (1635407247923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635407247921 : Int) * 1099511627776 = (1635407247921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082F00AtanPositive.lo) = q11EdgeS003G010082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635407247923 : Int) * 1099511627776 = (1635407247923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082F00AtanPositive.hi) = q11EdgeS003G010082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082F00 : EV := ⟨⟨((292488530739 : Rat) / 549755813888), ((292488530741 : Rat) / 549755813888)⟩, ⟨((583032908717 : Rat) / 549755813888), ((1166065817435 : Rat) / 1099511627776)⟩, ⟨((1635407247921 : Rat) / 1099511627776), ((1635407247923 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G010082F00AtU_exact : edge q11EdgeS003G010082F00U q11EdgeS003G010082Y = q11EdgeS003G010082F00 := by
  refine q11Edge082_exact q11EdgeS003G010082F00U q11EdgeS003G010082Y q11EdgeS003G010082F00LogArgument q11EdgeS003G010082F00AtanArgument q11EdgeS003G010082F00LogValue q11EdgeS003G010082F00AtanValue q11EdgeS003G010082F00
    q11EdgeS003G010082F00LogArgument_exact q11EdgeS003G010082F00AtanArgument_exact q11EdgeS003G010082F00LogValue_exact q11EdgeS003G010082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F00U = N3.frac (909483843223773407709) (316027281943320205000) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (316027281943320205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316027281943320204999 rfl
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (909483843223773407709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909483843223773407709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082F00LogValue.lo = N3.frac (583032908717) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G010082F00LogValue.hi = N3.frac (1166065817435) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (583032908717 : Int) * (549755813888 : Int) = (583032908717 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) = N3.frac (583032908717) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1166065817435 : Int) * (1099511627776 : Int) = (1166065817435 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) = N3.frac (1166065817435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082F00AtanValue.lo = N3.frac (1635407247921) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082F00AtanValue.hi = N3.frac (1635407247923) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((583032908717 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (33277094829 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) - (1 : Rat)) = N3.frac (33277094829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (909483843223773407709 : Int) * (33277094829 : Int) * (173737835595562445584770007040000 : Int) = (30264980096400876755540872636761 : Int) * 316027281943320205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) - (1 : Rat))) = N3.frac (30264980096400876755540872636761) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1635407247921 : Int) * (2171722944944530569809625088 : Int) = (777117190909255159918828125 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.lo) = N3.frac (777117190909255159918828125) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30264980096400876755540872636761 : Int) * 2171722944944530569809625088 + (777117190909255159918828125 : Int) * 173737835595562445584770007040000) * (173737835595562445584770007040000 : Int) = (92434355369141289549047122636761 : Int) * 173737835595562445584770007040000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.lo)) = N3.frac (92434355369141289549047122636761) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1166065817435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (66554189659 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) - (1 : Rat)) = N3.frac (66554189659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (909483843223773407709 : Int) * (66554189659 : Int) * (347475671191124891169540014080000 : Int) = (60529960193711237354305518681231 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) - (1 : Rat))) = N3.frac (60529960193711237354305518681231) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (1635407247923 : Int) * (2171722944944530569809625088 : Int) = (777117190910205525268984375 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.hi) = N3.frac (777117190910205525268984375) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((60529960193711237354305518681231 : Int) * 2171722944944530569809625088 + (777117190910205525268984375 : Int) * 347475671191124891169540014080000) * (347475671191124891169540014080000 : Int) = (184868710739344121397343018681231 : Int) * 347475671191124891169540014080000 * 2171722944944530569809625088 := rfl
  have hBridge77 : ((q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.hi)) = N3.frac (184868710739344121397343018681231) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173737835595562445584770007040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (584977061478 : Int) * 173737835595562445584770007040000 ≤ (92434355369141289549047122636761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109795156574504731345611481153536 rfl
  have hInt80 : (92434355369141289549047122636761 : Int) * 1099511627776 < ((584977061478 : Int)+1) * 173737835595562445584770007040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63942679021057714239158525886463 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.lo))) = N3.frac (584977061478) 1099511627776 := root129_rdn_cert (584977061478 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (347475671191124891169540014080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((584977061482 : Int)-1) * 347475671191124891169540014080000 < (184868710739344121397343018681231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344341400975731340664108016992255 rfl
  have hInt84 : (184868710739344121397343018681231 : Int) * 1099511627776 ≤ (584977061482 : Int) * 347475671191124891169540014080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3134270215393550505431997087744 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.hi))) = N3.frac (584977061482) 1099511627776 := root129_rup_cert (584977061482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082F00.g.lo = N3.frac (292488530739) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (584977061478 : Int) * 549755813888 = (292488530739 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.lo))) = q11EdgeS003G010082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082F00.g.hi = N3.frac (292488530741) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (584977061482 : Int) * 549755813888 = (292488530741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F00AtanValue.hi))) = q11EdgeS003G010082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082F00.l.lo = N3.frac (583032908717) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (583032908717 : Int) * 549755813888 = (583032908717 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.lo) = q11EdgeS003G010082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082F00.l.hi = N3.frac (1166065817435) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1166065817435 : Int) * 1099511627776 = (1166065817435 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F00LogValue.hi) = q11EdgeS003G010082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082F00.a.lo = N3.frac (1635407247921) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635407247921 : Int) * 1099511627776 = (1635407247921 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082F00AtanValue.lo = q11EdgeS003G010082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082F00.a.hi = N3.frac (1635407247923) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635407247923 : Int) * 1099511627776 = (1635407247923 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G010082F00AtanValue.hi = q11EdgeS003G010082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082F00_exact : edge (q11EdgeS003G010082X + frequencyEdge 0) q11EdgeS003G010082Y = q11EdgeS003G010082F00 := by
  rw [q11EdgeS003G010082F00U_exact]
  exact q11EdgeS003G010082F00AtU_exact

end Li2Lean.P0.Q11Data
end
