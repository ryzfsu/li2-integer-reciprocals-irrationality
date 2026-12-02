/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082P07U : Rat := ((35398547732298209243 : Rat) / 50555708726240425625)
def q11EdgeS004G032082P07LogArgument : Rat := ((3607414051918193755352698508754610633049 : Rat) / 2555879684812462318811590811981156640625)
def q11EdgeS004G032082P07AtanArgument : Rat := ((35398547732298209243 : Rat) / 48521715451562500000)
theorem q11EdgeS004G032082P07U_exact : q11EdgeS004G032082X - pinnedEdge 7 = q11EdgeS004G032082P07U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (36 : Int) * 404445669809923405000) * (50555708726240425625 : Int) = (35398547732298209243 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 7) = N3.frac (35398547732298209243) (50555708726240425625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P07U = N3.frac (35398547732298209243) (50555708726240425625) := rfl
  have hInt9 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35398547732298209243 : Int) * 50555708726240425625 = (35398547732298209243 : Int) * 50555708726240425625 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 7) = q11EdgeS004G032082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P07LogArgument_exact : q11EdgeS004G032082P07U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P07LogArgument := by
  have hBridge1 : q11EdgeS004G032082P07U = N3.frac (35398547732298209243) (50555708726240425625) := rfl
  have hInt2 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35398547732298209243 : Int) * (35398547732298209243 : Int) * (2555879684812462318811590811981156640625 : Int) = (1253057181555794692069007102504610633049 : Int) * 50555708726240425625 * 50555708726240425625 := rfl
  have hBridge6 : (q11EdgeS004G032082P07U * q11EdgeS004G032082P07U) = N3.frac (1253057181555794692069007102504610633049) (2555879684812462318811590811981156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07U ^ 2) = (q11EdgeS004G032082P07U * q11EdgeS004G032082P07U) := pow_two q11EdgeS004G032082P07U
  have hBridge8 : (q11EdgeS004G032082P07U ^ 2) = N3.frac (1253057181555794692069007102504610633049) (2555879684812462318811590811981156640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1253057181555794692069007102504610633049 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 2555879684812462318811590811981156640625) * (2555879684812462318811590811981156640625 : Int) = (3607414051918193755352698508754610633049 : Int) * 2555879684812462318811590811981156640625 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P07U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (3607414051918193755352698508754610633049) (2555879684812462318811590811981156640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P07LogArgument = N3.frac (3607414051918193755352698508754610633049) (2555879684812462318811590811981156640625) := rfl
  have hInt23 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3607414051918193755352698508754610633049 : Int) * 2555879684812462318811590811981156640625 = (3607414051918193755352698508754610633049 : Int) * 2555879684812462318811590811981156640625 := rfl
  have hBridge26 : ((q11EdgeS004G032082P07U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P07AtanArgument_exact : q11EdgeS004G032082P07U / q11EdgeS004G032082Y = q11EdgeS004G032082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P07U = N3.frac (35398547732298209243) (50555708726240425625) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35398547732298209243 : Int) * 80889133961984681 * (48521715451562500000 : Int) = (35398547732298209243 : Int) * 50555708726240425625 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P07U / q11EdgeS004G032082Y) = N3.frac (35398547732298209243) (48521715451562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P07AtanArgument = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hInt10 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35398547732298209243 : Int) * 48521715451562500000 = (35398547732298209243 : Int) * 48521715451562500000 := rfl
  have hBridge13 : (q11EdgeS004G032082P07U / q11EdgeS004G032082Y) = q11EdgeS004G032082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P07LogK : Int := 1
def q11EdgeS004G032082P07LogDown : Rat := ((775935134947 : Rat) / 1099511627776)
def q11EdgeS004G032082P07LogUp : Rat := ((193983783737 : Rat) / 274877906944)
def q11EdgeS004G032082P07LogY : Rat := ((-323576492829 : Rat) / 1875446762723)
theorem q11EdgeS004G032082P07LogK_exact : logRed q11EdgeS004G032082P07LogArgument = q11EdgeS004G032082P07LogK := by
  have hBridge1 : q11EdgeS004G032082P07LogArgument = N3.frac (3607414051918193755352698508754610633049) (2555879684812462318811590811981156640625) := rfl
  have hInt2 : (2555879684812462318811590811981156640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-369691421492073189116937813647338294926 : Int) * 3607414051918193755352698508754610633049 + (521789048478614778920429344476911917519 : Int) * 2555879684812462318811590811981156640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P07LogArgument.num = (3607414051918193755352698508754610633049 : Int) ∧ q11EdgeS004G032082P07LogArgument.den = (2555879684812462318811590811981156640625 : Nat) := N3.canonical hInt2 (-369691421492073189116937813647338294926) (521789048478614778920429344476911917519) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3607414051918193755352698508754610633049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3607414051918193755352698508754610633049 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3607414051918193755352698508754610633049 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2555879684812462318811590811981156640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2555879684812462318811590811981156640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2555879684812462318811590811981156640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5111759369624924637623181623962313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3607414051918193755352698508754610633049 : Int) * 1 * (5111759369624924637623181623962313281250 : Int) = (3607414051918193755352698508754610633049 : Int) * 2555879684812462318811590811981156640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P07LogArgument / pow2z (1 : Int)) = N3.frac (3607414051918193755352698508754610633049) (5111759369624924637623181623962313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5111759369624924637623181623962313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5111759369624924637623181623962313281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3607414051918193755352698508754610633049 : Int) * 3 ≤ (4 : Int) * 5111759369624924637623181623962313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9624795322745117284434630969585421225853 rfl
  have hBridge42 : (q11EdgeS004G032082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5111759369624924637623181623962313281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5111759369624924637623181623962313281249 rfl
  have hInt45 : (2 : Int) * 5111759369624924637623181623962313281250 ≤ (3607414051918193755352698508754610633049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598723416504731990811732278339205336647 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3607414051918193755352698508754610633049 : Int) - (Nat.log2 2555879684812462318811590811981156640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G032082P07LogDown_exact : rdn (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK) = q11EdgeS004G032082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogArgument = N3.frac (3607414051918193755352698508754610633049) (2555879684812462318811590811981156640625) := rfl
  have hInt10 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5111759369624924637623181623962313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3607414051918193755352698508754610633049 : Int) * 1 * (5111759369624924637623181623962313281250 : Int) = (3607414051918193755352698508754610633049 : Int) * 2555879684812462318811590811981156640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK) = N3.frac (3607414051918193755352698508754610633049) (5111759369624924637623181623962313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5111759369624924637623181623962313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (775935134947 : Int) * 5111759369624924637623181623962313281250 ≤ (3607414051918193755352698508754610633049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81439668755343630261558959774697125274 rfl
  have hInt18 : (3607414051918193755352698508754610633049 : Int) * 1099511627776 < ((775935134947 : Int)+1) * 5111759369624924637623181623962313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030319700869581007361622664187616155975 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK)) = N3.frac (775935134947) 1099511627776 := root129_rdn_cert (775935134947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P07LogDown = N3.frac (775935134947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775935134947 : Int) * 1099511627776 = (775935134947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK)) = q11EdgeS004G032082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P07LogUp_exact : rup (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK) = q11EdgeS004G032082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogArgument = N3.frac (3607414051918193755352698508754610633049) (2555879684812462318811590811981156640625) := rfl
  have hInt10 : (2555879684812462318811590811981156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5111759369624924637623181623962313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3607414051918193755352698508754610633049 : Int) * 1 * (5111759369624924637623181623962313281250 : Int) = (3607414051918193755352698508754610633049 : Int) * 2555879684812462318811590811981156640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK) = N3.frac (3607414051918193755352698508754610633049) (5111759369624924637623181623962313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5111759369624924637623181623962313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((775935134948 : Int)-1) * 5111759369624924637623181623962313281250 < (3607414051918193755352698508754610633049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81439668755343630261558959774697125273 rfl
  have hInt18 : (3607414051918193755352698508754610633049 : Int) * 1099511627776 ≤ (775935134948 : Int) * 5111759369624924637623181623962313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5030319700869581007361622664187616155976 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK)) = N3.frac (775935134948) 1099511627776 := root129_rup_cert (775935134948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P07LogUp = N3.frac (193983783737) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775935134948 : Int) * 274877906944 = (193983783737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P07LogArgument / pow2z q11EdgeS004G032082P07LogK)) = q11EdgeS004G032082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P07LogY_exact : logCoordinate q11EdgeS004G032082P07LogDown = q11EdgeS004G032082P07LogY := by
  have hBridge1 : q11EdgeS004G032082P07LogDown = N3.frac (775935134947) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((775935134947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323576492829 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P07LogDown - (1 : Rat)) = N3.frac (-323576492829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((775935134947 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1875446762723 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P07LogDown + (1 : Rat)) = N3.frac (1875446762723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-323576492829 : Int) * 1099511627776 * (1875446762723 : Int) = (-323576492829 : Int) * 1099511627776 * (1875446762723 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P07LogDown - (1 : Rat)) / (q11EdgeS004G032082P07LogDown + (1 : Rat))) = N3.frac (-323576492829) (1875446762723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P07LogDown = ((q11EdgeS004G032082P07LogDown - (1 : Rat)) / (q11EdgeS004G032082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P07LogDown = N3.frac (-323576492829) (1875446762723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt23 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-323576492829 : Int) * 1875446762723 = (-323576492829 : Int) * 1875446762723 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P07LogDown = q11EdgeS004G032082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P07LogH0 : Rat := ((209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628 : Rat) / 207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865)
def q11EdgeS004G032082P07LogH1 : Rat := ((60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329 : Rat) / 176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555)
def q11EdgeS004G032082P07LogH2 : Rat := ((3423505172380291020522619894712840664347244064385494168419789161852045311328 : Rat) / 16752868247327478865653500760126204143203154131228569293886143174971355658265)
def q11EdgeS004G032082P07LogH3 : Rat := ((139312905859618649500401341998158207408614293122535 : Rat) / 952598048558074462601011195886527783417564572404957)
def q11EdgeS004G032082P07LogH4 : Rat := ((39632621878293630281931188 : Rat) / 348212755421009885575098171)
def q11EdgeS004G032082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P07LogP1 : Rat := ((104701746711515888423241 : Rat) / 3517300559808180662374729)
def q11EdgeS004G032082P07LogP2 : Rat := ((10962455764442428155563898836285936085148944081 : Rat) / 12371403228026941072740405141383477706721617823441)
def q11EdgeS004G032082P07LogP3 : Rat := ((1147788266784848396904833656907133019590673658241555860669583169786521 : Rat) / 43513943499551893157541560415912218553774426314879400763340631623302222489)
def q11EdgeS004G032082P07LogP4 : Rat := ((120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561 : Rat) / 153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481)
def q11EdgeS004G032082P07LogP5 : Rat := ((12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201 : Rat) / 538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649)
def q11EdgeS004G032082P07LogP6 : Rat := ((1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441 : Rat) / 1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121)
theorem q11EdgeS004G032082P07LogH6_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 6 0 = q11EdgeS004G032082P07LogH6 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P07LogH5_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 5 1 = q11EdgeS004G032082P07LogH5 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104701746711515888423241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3517300559808180662374729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH6)) = q11EdgeS004G032082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 5 0 q11EdgeS004G032082P07LogH6 q11EdgeS004G032082P07LogH5 q11EdgeS004G032082P07LogH6_exact hBridge32
theorem q11EdgeS004G032082P07LogH4_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 4 2 = q11EdgeS004G032082P07LogH4 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH4 = N3.frac (39632621878293630281931188) (348212755421009885575098171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38690306157889987286122019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104701746711515888423241 : Int) * (1 : Int) * (38690306157889987286122019 : Int) = (104701746711515888423241 : Int) * 3517300559808180662374729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH5) = N3.frac (104701746711515888423241) (38690306157889987286122019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38690306157889987286122019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348212755421009885575098171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38690306157889987286122019 + (104701746711515888423241 : Int) * 9) * (348212755421009885575098171 : Int) = (39632621878293630281931188 : Int) * 9 * 38690306157889987286122019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH5)) = N3.frac (39632621878293630281931188) (348212755421009885575098171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348212755421009885575098171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348212755421009885575098171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39632621878293630281931188 : Int) * 348212755421009885575098171 = (39632621878293630281931188 : Int) * 348212755421009885575098171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH5)) = q11EdgeS004G032082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 4 1 q11EdgeS004G032082P07LogH5 q11EdgeS004G032082P07LogH4 q11EdgeS004G032082P07LogH5_exact hBridge32
theorem q11EdgeS004G032082P07LogH3_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 3 3 = q11EdgeS004G032082P07LogH3 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH3 = N3.frac (139312905859618649500401341998158207408614293122535) (952598048558074462601011195886527783417564572404957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P07LogH4 = N3.frac (39632621878293630281931188) (348212755421009885575098171) := rfl
  have hInt19 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348212755421009885575098171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136085435508296351800144456555218254773937796057851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104701746711515888423241 : Int) * (39632621878293630281931188 : Int) * (136085435508296351800144456555218254773937796057851 : Int) = (461067193046042528608126491848564662096642437812 : Int) * 3517300559808180662374729 * 348212755421009885575098171 := rfl
  have hBridge23 : ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH4) = N3.frac (461067193046042528608126491848564662096642437812) (136085435508296351800144456555218254773937796057851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136085435508296351800144456555218254773937796057851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (952598048558074462601011195886527783417564572404957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136085435508296351800144456555218254773937796057851 + (461067193046042528608126491848564662096642437812 : Int) * 7) * (952598048558074462601011195886527783417564572404957 : Int) = (139312905859618649500401341998158207408614293122535 : Int) * 7 * 136085435508296351800144456555218254773937796057851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH4)) = N3.frac (139312905859618649500401341998158207408614293122535) (952598048558074462601011195886527783417564572404957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (952598048558074462601011195886527783417564572404957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (952598048558074462601011195886527783417564572404957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139312905859618649500401341998158207408614293122535 : Int) * 952598048558074462601011195886527783417564572404957 = (139312905859618649500401341998158207408614293122535 : Int) * 952598048558074462601011195886527783417564572404957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH4)) = q11EdgeS004G032082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 3 2 q11EdgeS004G032082P07LogH4 q11EdgeS004G032082P07LogH3 q11EdgeS004G032082P07LogH4_exact hBridge32
theorem q11EdgeS004G032082P07LogH2_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 2 4 = q11EdgeS004G032082P07LogH2 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH2 = N3.frac (3423505172380291020522619894712840664347244064385494168419789161852045311328) (16752868247327478865653500760126204143203154131228569293886143174971355658265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P07LogH3 = N3.frac (139312905859618649500401341998158207408614293122535) (952598048558074462601011195886527783417564572404957) := rfl
  have hInt19 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (952598048558074462601011195886527783417564572404957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3350573649465495773130700152025240828640630826245713858777228634994271131653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104701746711515888423241 : Int) * (139312905859618649500401341998158207408614293122535 : Int) * (3350573649465495773130700152025240828640630826245713858777228634994271131653 : Int) = (14586304582959049478383948537519967141322647627956061928512105371554835935 : Int) * 3517300559808180662374729 * 952598048558074462601011195886527783417564572404957 := rfl
  have hBridge23 : ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH3) = N3.frac (14586304582959049478383948537519967141322647627956061928512105371554835935) (3350573649465495773130700152025240828640630826245713858777228634994271131653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3350573649465495773130700152025240828640630826245713858777228634994271131653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16752868247327478865653500760126204143203154131228569293886143174971355658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3350573649465495773130700152025240828640630826245713858777228634994271131653 + (14586304582959049478383948537519967141322647627956061928512105371554835935 : Int) * 5) * (16752868247327478865653500760126204143203154131228569293886143174971355658265 : Int) = (3423505172380291020522619894712840664347244064385494168419789161852045311328 : Int) * 5 * 3350573649465495773130700152025240828640630826245713858777228634994271131653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH3)) = N3.frac (3423505172380291020522619894712840664347244064385494168419789161852045311328) (16752868247327478865653500760126204143203154131228569293886143174971355658265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16752868247327478865653500760126204143203154131228569293886143174971355658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16752868247327478865653500760126204143203154131228569293886143174971355658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3423505172380291020522619894712840664347244064385494168419789161852045311328 : Int) * 16752868247327478865653500760126204143203154131228569293886143174971355658265 = (3423505172380291020522619894712840664347244064385494168419789161852045311328 : Int) * 16752868247327478865653500760126204143203154131228569293886143174971355658265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH3)) = q11EdgeS004G032082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 2 3 q11EdgeS004G032082P07LogH3 q11EdgeS004G032082P07LogH2 q11EdgeS004G032082P07LogH3_exact hBridge32
theorem q11EdgeS004G032082P07LogH1_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 1 5 = q11EdgeS004G032082P07LogH1 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH1 = N3.frac (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329) (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P07LogH2 = N3.frac (3423505172380291020522619894712840664347244064385494168419789161852045311328) (16752868247327478865653500760126204143203154131228569293886143174971355658265) := rfl
  have hInt19 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16752868247327478865653500760126204143203154131228569293886143174971355658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58924872864717635827025431289786456878220339630675806392798681421367710352507090062882894605895985185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104701746711515888423241 : Int) * (3423505172380291020522619894712840664347244064385494168419789161852045311328 : Int) * (58924872864717635827025431289786456878220339630675806392798681421367710352507090062882894605895985185 : Int) = (358446971424125770084563727299755456467043900982994352949335968814394517371248907645199888875774048 : Int) * 3517300559808180662374729 * 16752868247327478865653500760126204143203154131228569293886143174971355658265 := rfl
  have hBridge23 : ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH2) = N3.frac (358446971424125770084563727299755456467043900982994352949335968814394517371248907645199888875774048) (58924872864717635827025431289786456878220339630675806392798681421367710352507090062882894605895985185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58924872864717635827025431289786456878220339630675806392798681421367710352507090062882894605895985185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58924872864717635827025431289786456878220339630675806392798681421367710352507090062882894605895985185 + (358446971424125770084563727299755456467043900982994352949335968814394517371248907645199888875774048 : Int) * 3) * (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 : Int) = (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329 : Int) * 3 * 58924872864717635827025431289786456878220339630675806392798681421367710352507090062882894605895985185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH2)) = N3.frac (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329) (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329 : Int) * 176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 = (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329 : Int) * 176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH2)) = q11EdgeS004G032082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 1 4 q11EdgeS004G032082P07LogH2 q11EdgeS004G032082P07LogH1 q11EdgeS004G032082P07LogH2_exact hBridge32
theorem q11EdgeS004G032082P07LogH0_exact : hsum (q11EdgeS004G032082P07LogY ^ 2) 0 6 = q11EdgeS004G032082P07LogH0 := by
  have hBridge1 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt2 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge6 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge8 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P07LogH0 = N3.frac (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628) (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P07LogH1 = N3.frac (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329) (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555) := rfl
  have hInt19 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104701746711515888423241 : Int) * (60000213778990013137279122471685723247621471333624789451646689327810893904620836785818494272523307329 : Int) * (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) = (2094042395241539301526175744223221222278711234403945407108978807319161227092148929956105641824843148081612261095793423077763 : Int) * 3517300559808180662374729 * 176774618594152907481076293869359370634661018892027419178396044264103131057521270188648683817687955555 := rfl
  have hBridge23 : ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH1) = N3.frac (2094042395241539301526175744223221222278711234403945407108978807319161227092148929956105641824843148081612261095793423077763) (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 + (2094042395241539301526175744223221222278711234403945407108978807319161227092148929956105641824843148081612261095793423077763 : Int) * 1) * (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) = (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628 : Int) * 1 * 207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH1)) = N3.frac (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628) (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628 : Int) * 207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 = (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628 : Int) * 207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P07LogY ^ 2) * q11EdgeS004G032082P07LogH1)) = q11EdgeS004G032082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 0 5 q11EdgeS004G032082P07LogH1 q11EdgeS004G032082P07LogH0 q11EdgeS004G032082P07LogH1_exact hBridge32
theorem q11EdgeS004G032082P07LogP0_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P07LogP0 := by
  have hBridge1 : q11EdgeS004G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P07LogP1_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P07LogP1 := by
  have hBridge1 : q11EdgeS004G032082P07LogP1 = N3.frac (104701746711515888423241) (3517300559808180662374729) := rfl
  have hBridge2 : q11EdgeS004G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt4 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge8 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge10 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104701746711515888423241 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1 * 3517300559808180662374729 := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogP0 * (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104701746711515888423241 : Int) * 3517300559808180662374729 = (104701746711515888423241 : Int) * 3517300559808180662374729 := rfl
  have hBridge19 : (q11EdgeS004G032082P07LogP0 * (q11EdgeS004G032082P07LogY ^ 2)) = q11EdgeS004G032082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 0 q11EdgeS004G032082P07LogP0 q11EdgeS004G032082P07LogP1 q11EdgeS004G032082P07LogP0_exact hBridge19
theorem q11EdgeS004G032082P07LogP2_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P07LogP2 := by
  have hBridge1 : q11EdgeS004G032082P07LogP2 = N3.frac (10962455764442428155563898836285936085148944081) (12371403228026941072740405141383477706721617823441) := rfl
  have hBridge2 : q11EdgeS004G032082P07LogP1 = N3.frac (104701746711515888423241) (3517300559808180662374729) := rfl
  have hBridge3 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt4 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge8 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge10 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge9.trans hBridge8
  have hInt11 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12371403228026941072740405141383477706721617823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104701746711515888423241 : Int) * (104701746711515888423241 : Int) * (12371403228026941072740405141383477706721617823441 : Int) = (10962455764442428155563898836285936085148944081 : Int) * 3517300559808180662374729 * 3517300559808180662374729 := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogP1 * (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (10962455764442428155563898836285936085148944081) (12371403228026941072740405141383477706721617823441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12371403228026941072740405141383477706721617823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12371403228026941072740405141383477706721617823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10962455764442428155563898836285936085148944081 : Int) * 12371403228026941072740405141383477706721617823441 = (10962455764442428155563898836285936085148944081 : Int) * 12371403228026941072740405141383477706721617823441 := rfl
  have hBridge19 : (q11EdgeS004G032082P07LogP1 * (q11EdgeS004G032082P07LogY ^ 2)) = q11EdgeS004G032082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 1 q11EdgeS004G032082P07LogP1 q11EdgeS004G032082P07LogP2 q11EdgeS004G032082P07LogP1_exact hBridge19
theorem q11EdgeS004G032082P07LogP3_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P07LogP3 := by
  have hBridge1 : q11EdgeS004G032082P07LogP3 = N3.frac (1147788266784848396904833656907133019590673658241555860669583169786521) (43513943499551893157541560415912218553774426314879400763340631623302222489) := rfl
  have hBridge2 : q11EdgeS004G032082P07LogP2 = N3.frac (10962455764442428155563898836285936085148944081) (12371403228026941072740405141383477706721617823441) := rfl
  have hBridge3 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt4 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge8 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge10 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge9.trans hBridge8
  have hInt11 : (12371403228026941072740405141383477706721617823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43513943499551893157541560415912218553774426314879400763340631623302222489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10962455764442428155563898836285936085148944081 : Int) * (104701746711515888423241 : Int) * (43513943499551893157541560415912218553774426314879400763340631623302222489 : Int) = (1147788266784848396904833656907133019590673658241555860669583169786521 : Int) * 12371403228026941072740405141383477706721617823441 * 3517300559808180662374729 := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogP2 * (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (1147788266784848396904833656907133019590673658241555860669583169786521) (43513943499551893157541560415912218553774426314879400763340631623302222489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43513943499551893157541560415912218553774426314879400763340631623302222489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43513943499551893157541560415912218553774426314879400763340631623302222489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1147788266784848396904833656907133019590673658241555860669583169786521 : Int) * 43513943499551893157541560415912218553774426314879400763340631623302222489 = (1147788266784848396904833656907133019590673658241555860669583169786521 : Int) * 43513943499551893157541560415912218553774426314879400763340631623302222489 := rfl
  have hBridge19 : (q11EdgeS004G032082P07LogP2 * (q11EdgeS004G032082P07LogY ^ 2)) = q11EdgeS004G032082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 2 q11EdgeS004G032082P07LogP2 q11EdgeS004G032082P07LogP3 q11EdgeS004G032082P07LogP2_exact hBridge19
theorem q11EdgeS004G032082P07LogP4_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P07LogP4 := by
  have hBridge1 : q11EdgeS004G032082P07LogP4 = N3.frac (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561) (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481) := rfl
  have hBridge2 : q11EdgeS004G032082P07LogP3 = N3.frac (1147788266784848396904833656907133019590673658241555860669583169786521) (43513943499551893157541560415912218553774426314879400763340631623302222489) := rfl
  have hBridge3 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt4 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge8 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge10 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge9.trans hBridge8
  have hInt11 : (43513943499551893157541560415912218553774426314879400763340631623302222489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1147788266784848396904833656907133019590673658241555860669583169786521 : Int) * (104701746711515888423241 : Int) * (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 : Int) = (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561 : Int) * 43513943499551893157541560415912218553774426314879400763340631623302222489 * 3517300559808180662374729 := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogP3 * (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561) (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561 : Int) * 153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 = (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561 : Int) * 153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 := rfl
  have hBridge19 : (q11EdgeS004G032082P07LogP3 * (q11EdgeS004G032082P07LogY ^ 2)) = q11EdgeS004G032082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 3 q11EdgeS004G032082P07LogP3 q11EdgeS004G032082P07LogP4 q11EdgeS004G032082P07LogP3_exact hBridge19
theorem q11EdgeS004G032082P07LogP5_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P07LogP5 := by
  have hBridge1 : q11EdgeS004G032082P07LogP5 = N3.frac (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201) (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649) := rfl
  have hBridge2 : q11EdgeS004G032082P07LogP4 = N3.frac (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561) (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481) := rfl
  have hBridge3 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt4 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge8 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge10 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge9.trans hBridge8
  have hInt11 : (153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120175436387357021864430445609146978246360523085309639175163533462600283631832310109264934561 : Int) * (104701746711515888423241 : Int) * (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 : Int) = (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201 : Int) * 153051617830435417732533587765679108774598284755002094526749821873682364551966467695799726249080481 * 3517300559808180662374729 := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogP4 * (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201) (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201 : Int) * 538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 = (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201 : Int) * 538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 := rfl
  have hBridge19 : (q11EdgeS004G032082P07LogP4 * (q11EdgeS004G032082P07LogY ^ 2)) = q11EdgeS004G032082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 4 q11EdgeS004G032082P07LogP4 q11EdgeS004G032082P07LogP5 q11EdgeS004G032082P07LogP4_exact hBridge19
theorem q11EdgeS004G032082P07LogP6_exact : (q11EdgeS004G032082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P07LogP6 := by
  have hBridge1 : q11EdgeS004G032082P07LogP6 = N3.frac (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441) (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121) := rfl
  have hBridge2 : q11EdgeS004G032082P07LogP5 = N3.frac (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201) (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649) := rfl
  have hBridge3 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hInt4 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge8 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge10 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge9.trans hBridge8
  have hInt11 : (538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12582578101574944902367058207762739605769284292042092743426083612889281447343208711252927264217799210387205336532201 : Int) * (104701746711515888423241 : Int) * (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 : Int) = (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441 : Int) * 538328541074538219879764080083805457856712573788080062434466530143425835857242569137928531138324628909868854643450101564649 * 3517300559808180662374729 := rfl
  have hBridge15 : (q11EdgeS004G032082P07LogP5 * (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441) (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441 : Int) * 1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 = (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441 : Int) * 1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 := rfl
  have hBridge19 : (q11EdgeS004G032082P07LogP5 * (q11EdgeS004G032082P07LogY ^ 2)) = q11EdgeS004G032082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07LogY ^ 2) 5 q11EdgeS004G032082P07LogP5 q11EdgeS004G032082P07LogP6 q11EdgeS004G032082P07LogP5_exact hBridge19
def q11EdgeS004G032082P07LogPositive : QI := ⟨((378885904351 : Rat) / 1099511627776), ((378885904897 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P07LogPositive_exact : logPos q11EdgeS004G032082P07LogArgument q11EdgeS004G032082P07LogK = q11EdgeS004G032082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P07LogArgument q11EdgeS004G032082P07LogK q11EdgeS004G032082P07LogDown q11EdgeS004G032082P07LogUp q11EdgeS004G032082P07LogY q11EdgeS004G032082P07LogH0 q11EdgeS004G032082P07LogP6 q11EdgeS004G032082P07LogPositive
    q11EdgeS004G032082P07LogDown_exact q11EdgeS004G032082P07LogUp_exact q11EdgeS004G032082P07LogY_exact q11EdgeS004G032082P07LogH0_exact q11EdgeS004G032082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P07LogDown = N3.frac (775935134947) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P07LogUp = N3.frac (193983783737) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G032082P07LogY = N3.frac (-323576492829) (1875446762723) := rfl
  have hBridge7 : q11EdgeS004G032082P07LogH0 = N3.frac (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628) (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865) := rfl
  have hBridge8 : q11EdgeS004G032082P07LogP6 = N3.frac (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441) (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (775935134947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775935134946 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1875446762723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875446762722 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-323576492829 : Int) * 1 < (0 : Int) * 1875446762723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323576492828 rfl
  have hBridge16 : q11EdgeS004G032082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082P07LogY) = N3.frac (323576492829) (1875446762723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-323576492829) (1875446762723))
  have hInt18 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-323576492829 : Int) * (209350530708938753955235346576488322497113052142814769444378592912538108032130538048058590130079825278381121298824082525467628 : Int) * (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) = (-67740910498688265005396405508514403384489340889891806328994258083924997337847914346299542046597624761387661824677929905434480141413639612 : Int) * 1875446762723 * 207256488313697214653709170832265101274834340908410824037269614105218946805038389118102484488254982130299509037728289102389865 := rfl
  have hBridge22 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0) = N3.frac (-67740910498688265005396405508514403384489340889891806328994258083924997337847914346299542046597624761387661824677929905434480141413639612) (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67740910498688265005396405508514403384489340889891806328994258083924997337847914346299542046597624761387661824677929905434480141413639612 : Int) * (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) = (-135481820997376530010792811017028806768978681779783612657988516167849994675695828692599084093195249522775323649355859810868960282827279224 : Int) * 1 * 388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) = N3.frac (-135481820997376530010792811017028806768978681779783612657988516167849994675695828692599084093195249522775323649355859810868960282827279224) (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3551089576714488527000180034073235132033131182894423702597094184064238183002794783580891181908103595930091952667479576965292096095569315347385440094081435954483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323576492829 : Int) * (1317417905368966317728544586283841568534125985370592925392819580976849291229805402401792088186056034763699953614595814387485008948713283441 : Int) * (3551089576714488527000180034073235132033131182894423702597094184064238183002794783580891181908103595930091952667479576965292096095569315347385440094081435954483 : Int) = (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * 1875446762723 * 1893463278882194458350800917421939631009941102062718155582466465970583988299883587972557627740298623882694915762312187067638225416961677726857355121 := rfl
  have hBridge32 : ((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) = N3.frac (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589) (3551089576714488527000180034073235132033131182894423702597094184064238183002794783580891181908103595930091952667479576965292096095569315347385440094081435954483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1875446762723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-323576492829 : Int) * (-323576492829 : Int) * (3517300559808180662374729 : Int) = (104701746711515888423241 : Int) * 1875446762723 * 1875446762723 := rfl
  have hBridge37 : (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) = N3.frac (104701746711515888423241) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082P07LogY ^ 2) = (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogY) := pow_two q11EdgeS004G032082P07LogY
  have hBridge39 : (q11EdgeS004G032082P07LogY ^ 2) = N3.frac (104701746711515888423241) (3517300559808180662374729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3517300559808180662374729 - (104701746711515888423241 : Int) * 1) * (3517300559808180662374729 : Int) = (3412598813096664773951488 : Int) * 1 * 3517300559808180662374729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2)) = N3.frac (3412598813096664773951488) (3517300559808180662374729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3551089576714488527000180034073235132033131182894423702597094184064238183002794783580891181908103595930091952667479576965292096095569315347385440094081435954483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3517300559808180662374729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3445382010616884032651471554883735930116107620863750347510228181953284479300390037144126174327900319655308653967543410653870601524160508017587913680392632139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3412598813096664773951488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * 3517300559808180662374729 * (3445382010616884032651471554883735930116107620863750347510228181953284479300390037144126174327900319655308653967543410653870601524160508017587913680392632139776 : Int) = (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * 3551089576714488527000180034073235132033131182894423702597094184064238183002794783580891181908103595930091952667479576965292096095569315347385440094081435954483 * (3412598813096664773951488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))) = N3.frac (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589) (3445382010616884032651471554883735930116107620863750347510228181953284479300390037144126174327900319655308653967543410653870601524160508017587913680392632139776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3445382010616884032651471554883735930116107620863750347510228181953284479300390037144126174327900319655308653967543410653870601524160508017587913680392632139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * (1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 : Int) = (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * 1 * 3445382010616884032651471554883735930116107620863750347510228181953284479300390037144126174327900319655308653967543410653870601524160508017587913680392632139776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2)))) = N3.frac (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589) (1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G032082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G032082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((193983783737 : Int) * 1099511627776 - (775935134947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G032082P07LogUp - q11EdgeS004G032082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (775935134947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (775935134947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (775935134947 : Int) = (1 : Int) * 1099511627776 * (775935134947 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082P07LogUp - q11EdgeS004G032082P07LogDown) / q11EdgeS004G032082P07LogDown) = N3.frac (1) (775935134947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-135481820997376530010792811017028806768978681779783612657988516167849994675695828692599084093195249522775323649355859810868960282827279224 : Int) * 1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 - (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * 388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395) * (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) = (-33024650132861553599670663226335426371970072359246594160986861571698296885150553690304030027611001520239938639488414442241076469230578525831362219345546409544203 : Int) * 388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 * 1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) = N3.frac (-33024650132861553599670663226335426371970072359246594160986861571698296885150553690304030027611001520239938639488414442241076469230578525831362219345546409544203) (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33024650132861553599670663226335426371970072359246594160986861571698296885150553690304030027611001520239938639488414442241076469230578525831362219345546409544203 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840) * (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 : Int) = (3113714465994099264117738782774033259201150552608819748095466007248116375024344279218789185205189538832981313839529308630570909606569165829463895516821542427265462563889799653 : Int) * 94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogK : Rat) * L2.lo)) = N3.frac (3113714465994099264117738782774033259201150552608819748095466007248116375024344279218789185205189538832981313839529308630570909606569165829463895516821542427265462563889799653) (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-135481820997376530010792811017028806768978681779783612657988516167849994675695828692599084093195249522775323649355859810868960282827279224 : Int) * 1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 + (426285465409417530307632942892280233059354728947050220630847817152046259498634860381328936999684296150508532750280895163885458025438324588123780944589 : Int) * 388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395) * (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) = (-33024650085970152404634734892495802653819246722717573976811337302305036998425465145454195385664818450274666062932475839710178001203178143033146514651930505639413 : Int) * 388698510061260722521520901921708159823217804964788446983230090873568332084632790697284095450041129551646428395203800667154511796895002395 * 1722691005308442016325735777441867965058053810431875173755114090976642239650195018572063087163950159827654326983771705326935300762080254008793956840196316069888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) = N3.frac (-33024650085970152404634734892495802653819246722717573976811337302305036998425465145454195385664818450274666062932475839710178001203178143033146514651930505639413) (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775935134947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-33024650085970152404634734892495802653819246722717573976811337302305036998425465145454195385664818450274666062932475839710178001203178143033146514651930505639413 : Int) * 775935134947 + (1 : Int) * 94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840) * (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) = (-33024650085848044252774288409496267993801205298341103184487045805246176885913824711561641120780590922888783069321195707839998813116662459592030337855963114632693 : Int) * 94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 * 775935134947 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogUp - q11EdgeS004G032082P07LogDown) / q11EdgeS004G032082P07LogDown)) = N3.frac (-33024650085848044252774288409496267993801205298341103184487045805246176885913824711561641120780590922888783069321195707839998813116662459592030337855963114632693) (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-33024650085848044252774288409496267993801205298341103184487045805246176885913824711561641120780590922888783069321195707839998813116662459592030337855963114632693 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840) * (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 : Int) = (3113714470477656902952799171542336433131011862486672542225601421946323575436451771069270621935686071594804876457902797361153971215648861534144655235859333572780300556196584987 : Int) * 94748005291964310897915467759302738078192959573753134556531275003715323180760726021463469794017258790520987984107443792981441541914413970483667626210797383843840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogUp - q11EdgeS004G032082P07LogDown) / q11EdgeS004G032082P07LogDown)) + ((q11EdgeS004G032082P07LogK : Rat) * L2.hi)) = N3.frac (3113714470477656902952799171542336433131011862486672542225601421946323575436451771069270621935686071594804876457902797361153971215648861534144655235859333572780300556196584987) (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (378885904351 : Int) * 9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 ≤ (3113714465994099264117738782774033259201150552608819748095466007248116375024344279218789185205189538832981313839529308630570909606569165829463895516821542427265462563889799653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94236136024397387678770669835075679368962519915421846783091773540873157286763907302334332280666754665468998904984637544791881139246948421007992321012844088064014752549961728 rfl
  have hInt115 : (3113714465994099264117738782774033259201150552608819748095466007248116375024344279218789185205189538832981313839529308630570909606569165829463895516821542427265462563889799653 : Int) * 1099511627776 < ((378885904351 : Int)+1) * 9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8941637781742584776505367414510049335717493738262634351006222019995820719052264071734327749820893722640991189398719032287575209268545521603450666489678739911935985247450038271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogK : Rat) * L2.lo))) = N3.frac (378885904351) 1099511627776 := root129_rdn_cert (378885904351 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((378885904897 : Int)-1) * 9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 < (3113714470477656902952799171542336433131011862486672542225601421946323575436451771069270621935686071594804876457902797361153971215648861534144655235859333572780300556196584987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5266708656075478341219925182830998134971775218609801841737669010082876935724014241140897744606944867283965653073858562277637614456648286198613099358638766570225322508693798911 rfl
  have hInt119 : (3113714470477656902952799171542336433131011862486672542225601421946323575436451771069270621935686071594804876457902797361153971215648861534144655235859333572780300556196584987 : Int) * 1099511627776 ≤ (378885904897 : Int) * 9035873917766982164184138084345125015086456258178056197789313793536693876339027979036662082101560477306460188303703669832367090407792470024458658810691584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3769165261691503822964212901514126880114681039568254356051644783453816940615013737895764337494615610022494535229845107554729475951144183825845559452052817429774677491306201088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogUp - q11EdgeS004G032082P07LogDown) / q11EdgeS004G032082P07LogDown)) + ((q11EdgeS004G032082P07LogK : Rat) * L2.hi))) = N3.frac (378885904897) 1099511627776 := root129_rup_cert (378885904897 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082P07LogPositive.lo = N3.frac (378885904351) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082P07LogPositive.hi = N3.frac (378885904897) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (378885904351 : Int) * 1099511627776 = (378885904351 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogK : Rat) * L2.lo))) = q11EdgeS004G032082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (378885904897 : Int) * 1099511627776 = (378885904897 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082P07LogY * q11EdgeS004G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P07LogY) * q11EdgeS004G032082P07LogP6) / ((1 : Rat) - (q11EdgeS004G032082P07LogY ^ 2))))) + ((q11EdgeS004G032082P07LogUp - q11EdgeS004G032082P07LogDown) / q11EdgeS004G032082P07LogDown)) + ((q11EdgeS004G032082P07LogK : Rat) * L2.hi))) = q11EdgeS004G032082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082P07LogValue : QI := ⟨((378885904351 : Rat) / 1099511627776), ((378885904897 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P07LogValue_exact : logI q11EdgeS004G032082P07LogArgument = q11EdgeS004G032082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P07LogArgument q11EdgeS004G032082P07LogK q11EdgeS004G032082P07LogPositive q11EdgeS004G032082P07LogValue q11EdgeS004G032082P07LogK_exact q11EdgeS004G032082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P07LogArgument = N3.frac (3607414051918193755352698508754610633049) (2555879684812462318811590811981156640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2555879684812462318811590811981156640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555879684812462318811590811981156640624 rfl
  have hInt7 : (0 : Int) * 2555879684812462318811590811981156640625 < (3607414051918193755352698508754610633049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3607414051918193755352698508754610633048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P07LogPositive.lo = N3.frac (378885904351) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082P07LogPositive.hi = N3.frac (378885904897) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082P07LogValue.lo = N3.frac (378885904351) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082P07LogValue.hi = N3.frac (378885904897) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (378885904351 : Int) * 1099511627776 = (378885904351 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082P07LogPositive.lo = q11EdgeS004G032082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (378885904897 : Int) * 1099511627776 = (378885904897 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082P07LogPositive.hi = q11EdgeS004G032082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P07AtanMagnitude : Rat := ((35398547732298209243 : Rat) / 48521715451562500000)
def q11EdgeS004G032082P07AtanReduced : Rat := ((35398547732298209243 : Rat) / 48521715451562500000)
def q11EdgeS004G032082P07AtanRatio : Rat := ((-3970955425494663028 : Rat) / 300282505003144627729)
def q11EdgeS004G032082P07AtanDown : Rat := ((-7270006729 : Rat) / 549755813888)
def q11EdgeS004G032082P07AtanUp : Rat := ((-14540013457 : Rat) / 1099511627776)
def q11EdgeS004G032082P07AtanIndex : Nat := 3
theorem q11EdgeS004G032082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P07AtanArgument = q11EdgeS004G032082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P07AtanArgument = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt5 : (0 : Int) * 48521715451562500000 ≤ (35398547732298209243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35398547732298209243 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P07AtanMagnitude = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hInt8 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35398547732298209243 : Int) * 48521715451562500000 = (35398547732298209243 : Int) * 48521715451562500000 := rfl
  have hBridge11 : q11EdgeS004G032082P07AtanArgument = q11EdgeS004G032082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P07AtanMagnitude = q11EdgeS004G032082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P07AtanMagnitude = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (35398547732298209243 : Int) * 1 ≤ (1 : Int) * 48521715451562500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13123167719264290757 rfl
  have hBridge6 : q11EdgeS004G032082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P07AtanReduced = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hInt8 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35398547732298209243 : Int) * 48521715451562500000 = (35398547732298209243 : Int) * 48521715451562500000 := rfl
  have hBridge11 : q11EdgeS004G032082P07AtanMagnitude = q11EdgeS004G032082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P07AtanIndex_exact : atIdx q11EdgeS004G032082P07AtanReduced = q11EdgeS004G032082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P07AtanReduced = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt12 : (1 : Int) * 48521715451562500000 ≤ (35398547732298209243 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234666666406823173944 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt24 : (3 : Int) * 48521715451562500000 ≤ (35398547732298209243 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137623235503698173944 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt36 : (5 : Int) * 48521715451562500000 ≤ (35398547732298209243 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40579804600573173944 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P07AtanIndex]
theorem q11EdgeS004G032082P07AtanRatio_exact : (q11EdgeS004G032082P07AtanReduced - (q11EdgeS004G032082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P07AtanReduced * ((q11EdgeS004G032082P07AtanIndex : Rat) / 4)) = q11EdgeS004G032082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P07AtanReduced = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((35398547732298209243 : Int) * 4 - (3 : Int) * 48521715451562500000) * (48521715451562500000 : Int) = (-992738856373665757 : Int) * 48521715451562500000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P07AtanReduced - ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-992738856373665757) (48521715451562500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35398547732298209243 : Int) * (3 : Int) * (194086861806250000000 : Int) = (106195643196894627729 : Int) * 48521715451562500000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P07AtanReduced * ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (106195643196894627729) (194086861806250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 194086861806250000000 + (106195643196894627729 : Int) * 1) * (194086861806250000000 : Int) = (300282505003144627729 : Int) * 1 * 194086861806250000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P07AtanReduced * ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (300282505003144627729) (194086861806250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48521715451562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300282505003144627729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300282505003144627729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-992738856373665757 : Int) * 194086861806250000000 * (300282505003144627729 : Int) = (-3970955425494663028 : Int) * 48521715451562500000 * (300282505003144627729 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P07AtanReduced - ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P07AtanReduced * ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3970955425494663028) (300282505003144627729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P07AtanRatio = N3.frac (-3970955425494663028) (300282505003144627729) := rfl
  have hInt35 : (300282505003144627729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (300282505003144627729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3970955425494663028 : Int) * 300282505003144627729 = (-3970955425494663028 : Int) * 300282505003144627729 := rfl
  have hBridge38 : ((q11EdgeS004G032082P07AtanReduced - ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P07AtanReduced * ((q11EdgeS004G032082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P07AtanDown_exact : rdn q11EdgeS004G032082P07AtanRatio = q11EdgeS004G032082P07AtanDown := by
  have hBridge1 : q11EdgeS004G032082P07AtanRatio = N3.frac (-3970955425494663028) (300282505003144627729) := rfl
  have hInt2 : 0 < (300282505003144627729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14540013458 : Int) * 300282505003144627729 ≤ (-3970955425494663028 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236099583583174911154 rfl
  have hInt4 : (-3970955425494663028 : Int) * 1099511627776 < ((-14540013458 : Int)+1) * 300282505003144627729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182921419969716574 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P07AtanRatio) = N3.frac (-14540013458) 1099511627776 := root129_rdn_cert (-14540013458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14540013458 : Int) * 549755813888 = (-7270006729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P07AtanRatio) = q11EdgeS004G032082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P07AtanUp_exact : rup q11EdgeS004G032082P07AtanRatio = q11EdgeS004G032082P07AtanUp := by
  have hBridge1 : q11EdgeS004G032082P07AtanRatio = N3.frac (-3970955425494663028) (300282505003144627729) := rfl
  have hInt2 : 0 < (300282505003144627729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14540013457 : Int)-1) * 300282505003144627729 < (-3970955425494663028 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236099583583174911153 rfl
  have hInt4 : (-3970955425494663028 : Int) * 1099511627776 ≤ (-14540013457 : Int) * 300282505003144627729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64182921419969716575 rfl
  have hBridge5 : (rup q11EdgeS004G032082P07AtanRatio) = N3.frac (-14540013457) 1099511627776 := root129_rup_cert (-14540013457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P07AtanUp = N3.frac (-14540013457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14540013457 : Int) * 1099511627776 = (-14540013457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P07AtanRatio) = q11EdgeS004G032082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P07AtanH0 : Rat := ((8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G032082P07AtanH1 : Rat := ((9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G032082P07AtanH2 : Rat := ((19129251439066188438166833687640632321791245310624598878250408135320156917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G032082P07AtanH3 : Rat := ((9041811571412293010295815183828230244661001619359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G032082P07AtanH4 : Rat := ((3324070326959672882927015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G032082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P07AtanP1 : Rat := ((52852997839705279441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G032082P07AtanP2 : Rat := ((2793439380643890935463625675087897272481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G032082P07AtanP3 : Rat := ((147641645550519221405458605887554303669451526982759824363121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G032082P07AtanP4 : Rat := ((7803303573332124991512856573511457368745684934084190209047051029859599159895361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G032082P07AtanP5 : Rat := ((412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G032082P07AtanP6 : Rat := ((21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G032082P07AtanH6_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 6 0 = q11EdgeS004G032082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P07AtanH5_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 5 1 = q11EdgeS004G032082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-52852997839705279441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH6)) = q11EdgeS004G032082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P07AtanDown ^ 2) 5 0 q11EdgeS004G032082P07AtanH6 q11EdgeS004G032082P07AtanH5 q11EdgeS004G032082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2615ce6b74a3e03 : q11EdgeS004G032082P07AtanH4 = N3.frac (3324070326959672882927015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanH4_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 4 2 = q11EdgeS004G032082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH4 = N3.frac (3324070326959672882927015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d2615ce6b74a3e03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52852997839705279441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-52852997839705279441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH5) = N3.frac (-52852997839705279441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-52852997839705279441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324070326959672882927015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH5)) = N3.frac (3324070326959672882927015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324070326959672882927015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324070326959672882927015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH5)) = q11EdgeS004G032082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P07AtanDown ^ 2) 4 1 q11EdgeS004G032082P07AtanH5 q11EdgeS004G032082P07AtanH4 q11EdgeS004G032082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05ba8b15a6bd48a2 : q11EdgeS004G032082P07AtanH3 = N3.frac (9041811571412293010295815183828230244661001619359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanH3_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 3 3 = q11EdgeS004G032082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH3 = N3.frac (9041811571412293010295815183828230244661001619359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05ba8b15a6bd48a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P07AtanH4 = N3.frac (3324070326959672882927015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d2615ce6b74a3e03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-52852997839705279441 : Int) * (3324070326959672882927015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-175687081809828012783531229110134208582998615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH4) = N3.frac (-175687081809828012783531229110134208582998615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-175687081809828012783531229110134208582998615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041811571412293010295815183828230244661001619359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH4)) = N3.frac (9041811571412293010295815183828230244661001619359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041811571412293010295815183828230244661001619359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041811571412293010295815183828230244661001619359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH4)) = q11EdgeS004G032082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P07AtanDown ^ 2) 3 2 q11EdgeS004G032082P07AtanH4 q11EdgeS004G032082P07AtanH3 q11EdgeS004G032082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5f1f6f8e6a4a3ab4 : q11EdgeS004G032082P07AtanH2 = N3.frac (19129251439066188438166833687640632321791245310624598878250408135320156917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanH2_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 2 4 = q11EdgeS004G032082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH2 = N3.frac (19129251439066188438166833687640632321791245310624598878250408135320156917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f1f6f8e6a4a3ab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P07AtanH3 = N3.frac (9041811571412293010295815183828230244661001619359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05ba8b15a6bd48a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-52852997839705279441 : Int) * (9041811571412293010295815183828230244661001619359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-477886847450876120461912518256446480645752046342530532021802610298319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH3) = N3.frac (-477886847450876120461912518256446480645752046342530532021802610298319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-477886847450876120461912518256446480645752046342530532021802610298319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129251439066188438166833687640632321791245310624598878250408135320156917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH3)) = N3.frac (19129251439066188438166833687640632321791245310624598878250408135320156917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129251439066188438166833687640632321791245310624598878250408135320156917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129251439066188438166833687640632321791245310624598878250408135320156917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH3)) = q11EdgeS004G032082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P07AtanDown ^ 2) 2 3 q11EdgeS004G032082P07AtanH3 q11EdgeS004G032082P07AtanH2 q11EdgeS004G032082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d0427333d6f25f0 : q11EdgeS004G032082P07AtanH1 = N3.frac (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanH1_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 1 5 = q11EdgeS004G032082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH1 = N3.frac (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d0427333d6f25f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P07AtanH2 = N3.frac (19129251439066188438166833687640632321791245310624598878250408135320156917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f1f6f8e6a4a3ab4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52852997839705279441 : Int) * (19129251439066188438166833687640632321791245310624598878250408135320156917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1011038284984144365462091492958013708640185394784360269863781833734645948015042354989454043397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH2) = N3.frac (-1011038284984144365462091492958013708640185394784360269863781833734645948015042354989454043397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1011038284984144365462091492958013708640185394784360269863781833734645948015042354989454043397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH2)) = N3.frac (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH2)) = q11EdgeS004G032082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P07AtanDown ^ 2) 1 4 q11EdgeS004G032082P07AtanH2 q11EdgeS004G032082P07AtanH1 q11EdgeS004G032082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae4399fdfb8893b6 : q11EdgeS004G032082P07AtanH0 = N3.frac (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanH0_exact : hsum (-q11EdgeS004G032082P07AtanDown ^ 2) 0 6 = q11EdgeS004G032082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge8 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (-52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P07AtanH0 = N3.frac (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae4399fdfb8893b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P07AtanH1 = N3.frac (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d0427333d6f25f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52852997839705279441 : Int) * (9635961721436309391440202246889200940846530608831520129139640347207920757476359314193921524127483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-509289464046556025938316412457255877824611408727716602875088496380077298833601110189284079609475277697643736222977003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH1) = N3.frac (-509289464046556025938316412457255877824611408727716602875088496380077298833601110189284079609475277697643736222977003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-509289464046556025938316412457255877824611408727716602875088496380077298833601110189284079609475277697643736222977003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH1)) = N3.frac (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P07AtanDown ^ 2)) * q11EdgeS004G032082P07AtanH1)) = q11EdgeS004G032082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P07AtanDown ^ 2) 0 5 q11EdgeS004G032082P07AtanH1 q11EdgeS004G032082P07AtanH0 q11EdgeS004G032082P07AtanH1_exact hBridge33
theorem q11EdgeS004G032082P07AtanP0_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab2d860cd2216055 : q11EdgeS004G032082P07AtanP1 = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanP1_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP1 = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab2d860cd2216055
  have hBridge2 : q11EdgeS004G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge10 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52852997839705279441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07AtanP0 * (q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52852997839705279441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (52852997839705279441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P07AtanP0 * (q11EdgeS004G032082P07AtanDown ^ 2)) = q11EdgeS004G032082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07AtanDown ^ 2) 0 q11EdgeS004G032082P07AtanP0 q11EdgeS004G032082P07AtanP1 q11EdgeS004G032082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f74acd796d2e581c : q11EdgeS004G032082P07AtanP2 = N3.frac (2793439380643890935463625675087897272481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanP2_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP2 = N3.frac (2793439380643890935463625675087897272481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f74acd796d2e581c
  have hBridge2 : q11EdgeS004G032082P07AtanP1 = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab2d860cd2216055
  have hBridge3 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge10 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52852997839705279441 : Int) * (52852997839705279441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2793439380643890935463625675087897272481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07AtanP1 * (q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (2793439380643890935463625675087897272481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2793439380643890935463625675087897272481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2793439380643890935463625675087897272481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P07AtanP1 * (q11EdgeS004G032082P07AtanDown ^ 2)) = q11EdgeS004G032082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07AtanDown ^ 2) 1 q11EdgeS004G032082P07AtanP1 q11EdgeS004G032082P07AtanP2 q11EdgeS004G032082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3c4adeb8bc900f4c : q11EdgeS004G032082P07AtanP3 = N3.frac (147641645550519221405458605887554303669451526982759824363121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanP3_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP3 = N3.frac (147641645550519221405458605887554303669451526982759824363121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c4adeb8bc900f4c
  have hBridge2 : q11EdgeS004G032082P07AtanP2 = N3.frac (2793439380643890935463625675087897272481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f74acd796d2e581c
  have hBridge3 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge10 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2793439380643890935463625675087897272481 : Int) * (52852997839705279441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (147641645550519221405458605887554303669451526982759824363121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07AtanP2 * (q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (147641645550519221405458605887554303669451526982759824363121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147641645550519221405458605887554303669451526982759824363121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (147641645550519221405458605887554303669451526982759824363121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P07AtanP2 * (q11EdgeS004G032082P07AtanDown ^ 2)) = q11EdgeS004G032082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07AtanDown ^ 2) 2 q11EdgeS004G032082P07AtanP2 q11EdgeS004G032082P07AtanP3 q11EdgeS004G032082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ef25f119431ec15 : q11EdgeS004G032082P07AtanP4 = N3.frac (7803303573332124991512856573511457368745684934084190209047051029859599159895361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanP4_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP4 = N3.frac (7803303573332124991512856573511457368745684934084190209047051029859599159895361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ef25f119431ec15
  have hBridge2 : q11EdgeS004G032082P07AtanP3 = N3.frac (147641645550519221405458605887554303669451526982759824363121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3c4adeb8bc900f4c
  have hBridge3 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge10 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147641645550519221405458605887554303669451526982759824363121 : Int) * (52852997839705279441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7803303573332124991512856573511457368745684934084190209047051029859599159895361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07AtanP3 * (q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (7803303573332124991512856573511457368745684934084190209047051029859599159895361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7803303573332124991512856573511457368745684934084190209047051029859599159895361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7803303573332124991512856573511457368745684934084190209047051029859599159895361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P07AtanP3 * (q11EdgeS004G032082P07AtanDown ^ 2)) = q11EdgeS004G032082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07AtanDown ^ 2) 3 q11EdgeS004G032082P07AtanP3 q11EdgeS004G032082P07AtanP4 q11EdgeS004G032082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_107af46cc8739bf7 : q11EdgeS004G032082P07AtanP5 = N3.frac (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanP5_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP5 = N3.frac (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_107af46cc8739bf7
  have hBridge2 : q11EdgeS004G032082P07AtanP4 = N3.frac (7803303573332124991512856573511457368745684934084190209047051029859599159895361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ef25f119431ec15
  have hBridge3 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge10 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7803303573332124991512856573511457368745684934084190209047051029859599159895361 : Int) * (52852997839705279441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07AtanP4 * (q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P07AtanP4 * (q11EdgeS004G032082P07AtanDown ^ 2)) = q11EdgeS004G032082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07AtanDown ^ 2) 4 q11EdgeS004G032082P07AtanP4 q11EdgeS004G032082P07AtanP5 q11EdgeS004G032082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3824a824f347f7df : q11EdgeS004G032082P07AtanP6 = N3.frac (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanP6_exact : (q11EdgeS004G032082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P07AtanP6 = N3.frac (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3824a824f347f7df
  have hBridge2 : q11EdgeS004G032082P07AtanP5 = N3.frac (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_107af46cc8739bf7
  have hBridge3 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7270006729 : Int) * (-7270006729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (52852997839705279441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P07AtanDown ^ 2) = (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanDown) := pow_two q11EdgeS004G032082P07AtanDown
  have hBridge10 : (q11EdgeS004G032082P07AtanDown ^ 2) = N3.frac (52852997839705279441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (412427986903887289787859885441874318180535648021850850104301765848066496164393582803099948824573201 : Int) * (52852997839705279441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P07AtanP5 * (q11EdgeS004G032082P07AtanDown ^ 2)) = N3.frac (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P07AtanP5 * (q11EdgeS004G032082P07AtanDown ^ 2)) = q11EdgeS004G032082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P07AtanDown ^ 2) 5 q11EdgeS004G032082P07AtanP5 q11EdgeS004G032082P07AtanP6 q11EdgeS004G032082P07AtanP5_exact hBridge19
def q11EdgeS004G032082P07AtanSeries : QI := ⟨((-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001 : Rat) / (45045 * 2 ^ 507)), ((-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G032082P07AtanShifted : QI := ⟨((1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G032082P07AtanPositive : QI := ⟨((1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G032082P07AtanValue : QI := ⟨((86624723203 : Rat) / 137438953472), ((346498892813 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5a3db65e477e8873 : q11EdgeS004G032082P07AtanSeries.lo = N3.frac (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84a42d4851f553be : q11EdgeS004G032082P07AtanSeries.hi = N3.frac (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanSeries_exact : atser q11EdgeS004G032082P07AtanRatio = q11EdgeS004G032082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P07AtanRatio q11EdgeS004G032082P07AtanDown q11EdgeS004G032082P07AtanUp q11EdgeS004G032082P07AtanH0 q11EdgeS004G032082P07AtanP6 q11EdgeS004G032082P07AtanSeries
    q11EdgeS004G032082P07AtanDown_exact q11EdgeS004G032082P07AtanUp_exact q11EdgeS004G032082P07AtanH0_exact q11EdgeS004G032082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P07AtanDown = N3.frac (-7270006729) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P07AtanUp = N3.frac (-14540013457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P07AtanH0 = N3.frac (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae4399fdfb8893b6
  have hBridge7 : q11EdgeS004G032082P07AtanP6 = N3.frac (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3824a824f347f7df
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7270006729 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7270006728 rfl
  have hBridge11 : q11EdgeS004G032082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7270006729 : Int) * (8737279604648393154089061616195390541536658369209689736481338456829151182748387824077038400603669417227580179394216539157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-63520081518948277909265011815036104615754460344328610796221567364074405101939088194941737386780074325336016428582981383354481987453 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanH0) = N3.frac (-63520081518948277909265011815036104615754460344328610796221567364074405101939088194941737386780074325336016428582981383354481987453) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082P07AtanDown) = N3.frac (7270006729) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7270006729) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7270006729 : Int) * (21798055500865152207913654242162757727496218173879971924260397878318679265217633049983361307909535527524436233264860641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) = N3.frac (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) / (13 : Rat)) = N3.frac (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-63520081518948277909265011815036104615754460344328610796221567364074405101939088194941737386780074325336016428582981383354481987453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanH0) - (((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) / (13 : Rat))) = N3.frac (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-63520081518948277909265011815036104615754460344328610796221567364074405101939088194941737386780074325336016428582981383354481987453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (158472010170405121873141473391502644192094254446159487927704170923594121464524967922831830046540564208367216127766950499317253289 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-249570966489918470056912998290391823074001578624348268406692457930098310807669329149669204897776861945825103563887568670865463216237369713972283749546585231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanH0) + (((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) / (13 : Rat))) = N3.frac (-249570966489918470056912998290391823074001578624348268406692457930098310807669329149669204897776861945825103563887568670865463216237369713972283749546585231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-14540013457 : Int) * 549755813888 - (-7270006729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G032082P07AtanUp - q11EdgeS004G032082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-249570966489918470056912998290391823074001578624348268406692457930098310807669329149669204897776861945825103563887568670865463216237369713972283749546585231 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanH0) + (((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P07AtanUp - q11EdgeS004G032082P07AtanDown)) = N3.frac (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082P07AtanSeries.lo = N3.frac (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a3db65e477e8873
  have hBridge53 : q11EdgeS004G032082P07AtanSeries.hi = N3.frac (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84a42d4851f553be
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanH0) - (((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) / (13 : Rat))) = q11EdgeS004G032082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082P07AtanDown * q11EdgeS004G032082P07AtanH0) + (((-q11EdgeS004G032082P07AtanDown) * q11EdgeS004G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P07AtanUp - q11EdgeS004G032082P07AtanDown)) = q11EdgeS004G032082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bbfd2133c9c0f0f7 : q11EdgeS004G032082P07AtanShifted.lo = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d98156af77e07f : q11EdgeS004G032082P07AtanShifted.hi = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanShifted_exact : atanS q11EdgeS004G032082P07AtanReduced = q11EdgeS004G032082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P07AtanReduced q11EdgeS004G032082P07AtanRatio q11EdgeS004G032082P07AtanIndex q11EdgeS004G032082P07AtanSeries q11EdgeS004G032082P07AtanShifted
    q11EdgeS004G032082P07AtanIndex_exact q11EdgeS004G032082P07AtanRatio_exact q11EdgeS004G032082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P07AtanSeries.lo = N3.frac (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a3db65e477e8873
  have hBridge9 : q11EdgeS004G032082P07AtanSeries.hi = N3.frac (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84a42d4851f553be
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-249570966489918470056914096501422303981496159494758871520016709143281622692920668139573705405038611103852808788469791196975427201045135138939244018111878001 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P07AtanSeries.lo) = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-249570966472753044831206959464392793872825653790065357843173948959096025010998812795282444355989851641565460516903388481367933757213266434617603474690403471 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P07AtanSeries.hi) = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P07AtanShifted.lo = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbfd2133c9c0f0f7
  have hBridge21 : q11EdgeS004G032082P07AtanShifted.hi = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62d98156af77e07f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P07AtanSeries.lo) = q11EdgeS004G032082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P07AtanSeries.hi) = q11EdgeS004G032082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cc2b7f76f44bce28 : q11EdgeS004G032082P07AtanPositive.lo = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc36e4b1900ab9ac : q11EdgeS004G032082P07AtanPositive.hi = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P07AtanPositive_exact : atanP q11EdgeS004G032082P07AtanMagnitude = q11EdgeS004G032082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P07AtanMagnitude q11EdgeS004G032082P07AtanReduced q11EdgeS004G032082P07AtanShifted q11EdgeS004G032082P07AtanPositive
    q11EdgeS004G032082P07AtanReduced_exact q11EdgeS004G032082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P07AtanMagnitude = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hInt5 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (35398547732298209243 : Int) * 1 ≤ (1 : Int) * 48521715451562500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13123167719264290757 rfl
  have hBridge8 : q11EdgeS004G032082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P07AtanShifted.lo = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbfd2133c9c0f0f7
  have hBridge10 : q11EdgeS004G032082P07AtanShifted.hi = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62d98156af77e07f
  have hBridge11 : q11EdgeS004G032082P07AtanPositive.lo = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc2b7f76f44bce28
  have hBridge12 : q11EdgeS004G032082P07AtanPositive.hi = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc36e4b1900ab9ac
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G032082P07AtanShifted.lo = q11EdgeS004G032082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G032082P07AtanShifted.hi = q11EdgeS004G032082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G032082P07AtanValue_exact : atanI q11EdgeS004G032082P07AtanArgument = q11EdgeS004G032082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P07AtanArgument q11EdgeS004G032082P07AtanMagnitude q11EdgeS004G032082P07AtanPositive q11EdgeS004G032082P07AtanValue
    q11EdgeS004G032082P07AtanMagnitude_exact q11EdgeS004G032082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P07AtanArgument = N3.frac (35398547732298209243) (48521715451562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48521715451562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48521715451562499999 rfl
  have hInt7 : (0 : Int) * 48521715451562500000 ≤ (35398547732298209243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35398547732298209243 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P07AtanPositive.lo = N3.frac (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc2b7f76f44bce28
  have hBridge10 : q11EdgeS004G032082P07AtanPositive.hi = N3.frac (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc36e4b1900ab9ac
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (692997785624 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48752345788362586037721496537244986166013084069876884290553089778127896066679452596997518865093167904022433085025755812036318268453623196535130736943489764621507574628352 rfl
  have hInt13 : (1134452979155454659174187188538874616814440818677016286154082891123522611998814687059286060471576783362336541493697879294608162388290623751902608912031305773543469958680927 : Int) * 1099511627776 < ((692997785624 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1751172946358630950763354307827979669737290638635321521987216193374830439615065729589488092814842778859425939553230389190529493756807699192224433780432510235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P07AtanPositive.lo) = N3.frac (692997785624) 1099511627776 := root129_rdn_cert (692997785624 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((692997785626 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48752347767516529654404464855650966808756628905756852109756763980569781056171478242590575332207544948184700584148714363842295695274979930109485707934831232610485170864127 rfl
  have hInt17 : (1134452979157091681692781999183826701265841361349276018568779335275170070926210797344358885469193262837725174424367225900742747754702518498620419069094168045219644073979553 : Int) * 1099511627776 ≤ (692997785626 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1751172944379477007146671339509573689094547093799441554168012519172388554625573703943895036347728401815263672054107430638723516329986342458650078809441168767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS004G032082P07AtanPositive.hi) = N3.frac (692997785626) 1099511627776 := root129_rup_cert (692997785626 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P07AtanValue.lo = N3.frac (86624723203) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G032082P07AtanValue.hi = N3.frac (346498892813) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (692997785624 : Int) * 137438953472 = (86624723203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P07AtanPositive.lo) = q11EdgeS004G032082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (692997785626 : Int) * 549755813888 = (346498892813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P07AtanPositive.hi) = q11EdgeS004G032082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P07 : EV := ⟨⟨((27896590617 : Rat) / 1099511627776), ((27896590811 : Rat) / 1099511627776)⟩, ⟨((378885904351 : Rat) / 2199023255552), ((378885904897 : Rat) / 2199023255552)⟩, ⟨((86624723203 : Rat) / 137438953472), ((346498892813 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G032082P07AtU_exact : edge q11EdgeS004G032082P07U q11EdgeS004G032082Y = q11EdgeS004G032082P07 := by
  refine q11Edge082_exact q11EdgeS004G032082P07U q11EdgeS004G032082Y q11EdgeS004G032082P07LogArgument q11EdgeS004G032082P07AtanArgument q11EdgeS004G032082P07LogValue q11EdgeS004G032082P07AtanValue q11EdgeS004G032082P07
    q11EdgeS004G032082P07LogArgument_exact q11EdgeS004G032082P07AtanArgument_exact q11EdgeS004G032082P07LogValue_exact q11EdgeS004G032082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P07U = N3.frac (35398547732298209243) (50555708726240425625) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (50555708726240425625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50555708726240425624 rfl
  have hInt18 : (0 : Int) * 50555708726240425625 ≤ (35398547732298209243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35398547732298209243 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P07LogValue.lo = N3.frac (378885904351) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082P07LogValue.hi = N3.frac (378885904897) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (378885904351 : Int) * (2199023255552 : Int) = (378885904351 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) = N3.frac (378885904351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (378885904897 : Int) * (2199023255552 : Int) = (378885904897 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) = N3.frac (378885904897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P07AtanValue.lo = N3.frac (86624723203) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G032082P07AtanValue.hi = N3.frac (346498892813) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((378885904351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1820137351201 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1820137351201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (111173179189915875887357624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35398547732298209243 : Int) * (-1820137351201 : Int) * (111173179189915875887357624320000 : Int) = (-64430218905827427807789675350843 : Int) * 50555708726240425625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) - (1 : Rat))) = N3.frac (-64430218905827427807789675350843) (111173179189915875887357624320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (347416184968487112147992576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (86624723203 : Int) * (347416184968487112147992576 : Int) = (210159008516316485817734375 : Int) * 80889133961984681 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.lo) = N3.frac (210159008516316485817734375) (347416184968487112147992576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (111173179189915875887357624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (347416184968487112147992576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (111173179189915875887357624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-64430218905827427807789675350843 : Int) * 347416184968487112147992576 + (210159008516316485817734375 : Int) * 111173179189915875887357624320000) * (111173179189915875887357624320000 : Int) = (2820663819393847653885324649157 : Int) * 111173179189915875887357624320000 * 347416184968487112147992576 := rfl
  have hBridge57 : ((q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.lo)) = N3.frac (2820663819393847653885324649157) (111173179189915875887357624320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((378885904897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1820137350655 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1820137350655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50555708726240425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22234635837983175177471524864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35398547732298209243 : Int) * (-1820137350655 : Int) * (22234635837983175177471524864000 : Int) = (-12886043777299964149190970620833 : Int) * 50555708726240425625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) - (1 : Rat))) = N3.frac (-12886043777299964149190970620833) (22234635837983175177471524864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (346498892813 : Int) * (1389664739873948448591970304 : Int) = (840636034067692029043515625 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.hi) = N3.frac (840636034067692029043515625) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22234635837983175177471524864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22234635837983175177471524864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12886043777299964149190970620833 : Int) * 1389664739873948448591970304 + (840636034067692029043515625 : Int) * 22234635837983175177471524864000) * (22234635837983175177471524864000 : Int) = (564132767783108315505279379167 : Int) * 22234635837983175177471524864000 * 1389664739873948448591970304 := rfl
  have hBridge77 : ((q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.hi)) = N3.frac (564132767783108315505279379167) (22234635837983175177471524864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (111173179189915875887357624320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (27896590617 : Int) * 111173179189915875887357624320000 ≤ (2820663819393847653885324649157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19131827264614704304106170744832 rfl
  have hInt80 : (2820663819393847653885324649157 : Int) * 1099511627776 < ((27896590617 : Int)+1) * 111173179189915875887357624320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92041351925301171583251453575167 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.lo))) = N3.frac (27896590617) 1099511627776 := root129_rdn_cert (27896590617 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22234635837983175177471524864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((27896590811 : Int)-1) * 22234635837983175177471524864000 < (564132767783108315505279379167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5407541307658850551805973102591 rfl
  have hInt84 : (564132767783108315505279379167 : Int) * 1099511627776 ≤ (27896590811 : Int) * 22234635837983175177471524864000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16827094530324324625665551761408 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.hi))) = N3.frac (27896590811) 1099511627776 := root129_rup_cert (27896590811 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P07.g.lo = N3.frac (27896590617) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27896590617 : Int) * 1099511627776 = (27896590617 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.lo))) = q11EdgeS004G032082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P07.g.hi = N3.frac (27896590811) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27896590811 : Int) * 1099511627776 = (27896590811 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P07AtanValue.hi))) = q11EdgeS004G032082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P07.l.lo = N3.frac (378885904351) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (378885904351 : Int) * 2199023255552 = (378885904351 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.lo) = q11EdgeS004G032082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P07.l.hi = N3.frac (378885904897) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (378885904897 : Int) * 2199023255552 = (378885904897 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P07LogValue.hi) = q11EdgeS004G032082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P07.a.lo = N3.frac (86624723203) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (86624723203 : Int) * 137438953472 = (86624723203 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G032082P07AtanValue.lo = q11EdgeS004G032082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P07.a.hi = N3.frac (346498892813) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (346498892813 : Int) * 549755813888 = (346498892813 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G032082P07AtanValue.hi = q11EdgeS004G032082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P07_exact : edge (q11EdgeS004G032082X - pinnedEdge 7) q11EdgeS004G032082Y = q11EdgeS004G032082P07 := by
  rw [q11EdgeS004G032082P07U_exact]
  exact q11EdgeS004G032082P07AtU_exact

end Li2Lean.P0.Q11Data
end
