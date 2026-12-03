/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P08U : Rat := ((5738551009246623260839 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082P08LogArgument : Rat := ((33744604496216021743224350305888861430983921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082P08AtanArgument : Rat := ((5738551009246623260839 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082P08U_exact : q11EdgeS002G022082X - pinnedEdge 8 = q11EdgeS002G022082P08U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (40 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (5738551009246623260839 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 8) = N3.frac (5738551009246623260839) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P08U = N3.frac (5738551009246623260839) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5738551009246623260839 : Int) * 5031030560458060805000 = (5738551009246623260839 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 8) = q11EdgeS002G022082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P08LogArgument_exact : q11EdgeS002G022082P08U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P08LogArgument := by
  have hBridge1 : q11EdgeS002G022082P08U = N3.frac (5738551009246623260839) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5738551009246623260839 : Int) * (5738551009246623260839 : Int) * (25311268500262949416796221301077248025000000 : Int) = (32930967685725438405721850305888861430983921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082P08U * q11EdgeS002G022082P08U) = N3.frac (32930967685725438405721850305888861430983921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08U ^ 2) = (q11EdgeS002G022082P08U * q11EdgeS002G022082P08U) := pow_two q11EdgeS002G022082P08U
  have hBridge8 : (q11EdgeS002G022082P08U ^ 2) = N3.frac (32930967685725438405721850305888861430983921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32930967685725438405721850305888861430983921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (33744604496216021743224350305888861430983921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P08U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P08LogArgument = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33744604496216021743224350305888861430983921 : Int) * 25311268500262949416796221301077248025000000 = (33744604496216021743224350305888861430983921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P08U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P08AtanArgument_exact : q11EdgeS002G022082P08U / q11EdgeS002G022082Y = q11EdgeS002G022082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P08U = N3.frac (5738551009246623260839) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5738551009246623260839 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (5738551009246623260839 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P08U / q11EdgeS002G022082Y) = N3.frac (5738551009246623260839) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P08AtanArgument = N3.frac (5738551009246623260839) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5738551009246623260839 : Int) * 902018187450000000000 = (5738551009246623260839 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P08U / q11EdgeS002G022082Y) = q11EdgeS002G022082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P08LogK : Int := 0
def q11EdgeS002G022082P08LogDown : Rat := ((732926226473 : Rat) / 549755813888)
def q11EdgeS002G022082P08LogUp : Rat := ((1465852452947 : Rat) / 1099511627776)
def q11EdgeS002G022082P08LogY : Rat := ((183170412585 : Rat) / 1282682040361)
theorem q11EdgeS002G022082P08LogK_exact : logRed q11EdgeS002G022082P08LogArgument = q11EdgeS002G022082P08LogK := by
  have hBridge1 : q11EdgeS002G022082P08LogArgument = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1957464844899483813048745496419119090054481 : Int) * 33744604496216021743224350305888861430983921 + (-2609662846636616011181803268530807145002773 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P08LogArgument.num = (33744604496216021743224350305888861430983921 : Int) ∧ q11EdgeS002G022082P08LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (1957464844899483813048745496419119090054481) (-2609662846636616011181803268530807145002773) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33744604496216021743224350305888861430983921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33744604496216021743224350305888861430983921 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33744604496216021743224350305888861430983921 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33744604496216021743224350305888861430983921 : Int) * 1 * (25311268500262949416796221301077248025000000 : Int) = (33744604496216021743224350305888861430983921 : Int) * 25311268500262949416796221301077248025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P08LogArgument / pow2z (0 : Int)) = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33744604496216021743224350305888861430983921 : Int) * 3 ≤ (4 : Int) * 25311268500262949416796221301077248025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11260512403732437511834286642407807048237 rfl
  have hBridge42 : (q11EdgeS002G022082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt45 : (2 : Int) * 25311268500262949416796221301077248025000000 ≤ (33744604496216021743224350305888861430983921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50611276488122166396080608315512088242951763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33744604496216021743224350305888861430983921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G022082P08LogDown_exact : rdn (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK) = q11EdgeS002G022082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogArgument = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33744604496216021743224350305888861430983921 : Int) * 1 * (25311268500262949416796221301077248025000000 : Int) = (33744604496216021743224350305888861430983921 : Int) * 25311268500262949416796221301077248025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK) = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25311268500262949416796221301077248025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465852452946 : Int) * 25311268500262949416796221301077248025000000 ≤ (33744604496216021743224350305888861430983921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6539450812153376779965940850951728342989696 rfl
  have hInt18 : (33744604496216021743224350305888861430983921 : Int) * 1099511627776 < ((1465852452946 : Int)+1) * 25311268500262949416796221301077248025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18771817688109572636830280450125519682010303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK)) = N3.frac (1465852452946) 1099511627776 := root129_rdn_cert (1465852452946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P08LogDown = N3.frac (732926226473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465852452946 : Int) * 549755813888 = (732926226473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK)) = q11EdgeS002G022082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P08LogUp_exact : rup (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK) = q11EdgeS002G022082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogArgument = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33744604496216021743224350305888861430983921 : Int) * 1 * (25311268500262949416796221301077248025000000 : Int) = (33744604496216021743224350305888861430983921 : Int) * 25311268500262949416796221301077248025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK) = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25311268500262949416796221301077248025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465852452947 : Int)-1) * 25311268500262949416796221301077248025000000 < (33744604496216021743224350305888861430983921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6539450812153376779965940850951728342989695 rfl
  have hInt18 : (33744604496216021743224350305888861430983921 : Int) * 1099511627776 ≤ (1465852452947 : Int) * 25311268500262949416796221301077248025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18771817688109572636830280450125519682010304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK)) = N3.frac (1465852452947) 1099511627776 := root129_rup_cert (1465852452947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P08LogUp = N3.frac (1465852452947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465852452947 : Int) * 1099511627776 = (1465852452947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P08LogArgument / pow2z q11EdgeS002G022082P08LogK)) = q11EdgeS002G022082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P08LogY_exact : logCoordinate q11EdgeS002G022082P08LogDown = q11EdgeS002G022082P08LogY := by
  have hBridge1 : q11EdgeS002G022082P08LogDown = N3.frac (732926226473) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732926226473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (183170412585 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P08LogDown - (1 : Rat)) = N3.frac (183170412585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732926226473 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282682040361 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P08LogDown + (1 : Rat)) = N3.frac (1282682040361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183170412585 : Int) * 549755813888 * (1282682040361 : Int) = (183170412585 : Int) * 549755813888 * (1282682040361 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P08LogDown - (1 : Rat)) / (q11EdgeS002G022082P08LogDown + (1 : Rat))) = N3.frac (183170412585) (1282682040361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P08LogDown = ((q11EdgeS002G022082P08LogDown - (1 : Rat)) / (q11EdgeS002G022082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P08LogDown = N3.frac (183170412585) (1282682040361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt23 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183170412585 : Int) * 1282682040361 = (183170412585 : Int) * 1282682040361 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P08LogDown = q11EdgeS002G022082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P08LogH0 : Rat := ((934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052 : Rat) / 928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277)
def q11EdgeS002G022082P08LogH1 : Rat := ((571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557 : Rat) / 1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311)
def q11EdgeS002G022082P08LogH2 : Rat := ((348005180049021801749568854778237834871735560345803014449628690189635954272 : Rat) / 1714647352410296309560374912962778065855214161447817780009632393576072871985)
def q11EdgeS002G022082P08LogH3 : Rat := ((30256320510732789599791961784408409570110548041751 : Rat) / 208433144725503449710729562065876213929031524274157)
def q11EdgeS002G022082P08LogH4 : Rat := ((18399967983730270500553556 : Rat) / 162882048449801145268021779)
def q11EdgeS002G022082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P08LogP1 : Rat := ((33551400046559126382225 : Rat) / 1645273216664658033010321)
def q11EdgeS002G022082P08LogP2 : Rat := ((1125696445084247747968919979476000016795950625 : Rat) / 2706923957474070775464020286569820960117292523041)
def q11EdgeS002G022082P08LogP3 : Rat := ((37768691760011072945903317034618851839288595712843887858985977640625 : Rat) / 4453629486779990414442532241461761210013543276487838389635408814483306161)
def q11EdgeS002G022082P08LogP4 : Rat := ((1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625 : Rat) / 7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681)
def q11EdgeS002G022082P08LogP5 : Rat := ((42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625 : Rat) / 12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601)
def q11EdgeS002G022082P08LogP6 : Rat := ((1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625 : Rat) / 19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921)
theorem q11EdgeS002G022082P08LogH6_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 6 0 = q11EdgeS002G022082P08LogH6 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P08LogH5_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 5 1 = q11EdgeS002G022082P08LogH5 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33551400046559126382225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1645273216664658033010321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH6)) = q11EdgeS002G022082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 5 0 q11EdgeS002G022082P08LogH6 q11EdgeS002G022082P08LogH5 q11EdgeS002G022082P08LogH6_exact hBridge32
theorem q11EdgeS002G022082P08LogH4_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 4 2 = q11EdgeS002G022082P08LogH4 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH4 = N3.frac (18399967983730270500553556) (162882048449801145268021779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18098005383311238363113531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33551400046559126382225 : Int) * (1 : Int) * (18098005383311238363113531 : Int) = (33551400046559126382225 : Int) * 1645273216664658033010321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH5) = N3.frac (33551400046559126382225) (18098005383311238363113531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18098005383311238363113531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162882048449801145268021779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18098005383311238363113531 + (33551400046559126382225 : Int) * 9) * (162882048449801145268021779 : Int) = (18399967983730270500553556 : Int) * 9 * 18098005383311238363113531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH5)) = N3.frac (18399967983730270500553556) (162882048449801145268021779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162882048449801145268021779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162882048449801145268021779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18399967983730270500553556 : Int) * 162882048449801145268021779 = (18399967983730270500553556 : Int) * 162882048449801145268021779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH5)) = q11EdgeS002G022082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 4 1 q11EdgeS002G022082P08LogH5 q11EdgeS002G022082P08LogH4 q11EdgeS002G022082P08LogH5_exact hBridge32
theorem q11EdgeS002G022082P08LogH3_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 3 3 = q11EdgeS002G022082P08LogH3 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH3 = N3.frac (30256320510732789599791961784408409570110548041751) (208433144725503449710729562065876213929031524274157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P08LogH4 = N3.frac (18399967983730270500553556) (162882048449801145268021779) := rfl
  have hInt19 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162882048449801145268021779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29776163532214778530104223152268030561290217753451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33551400046559126382225 : Int) * (18399967983730270500553556 : Int) * (29776163532214778530104223152268030561290217753451 : Int) = (68593854074001581383962661734339858402904326900 : Int) * 1645273216664658033010321 * 162882048449801145268021779 := rfl
  have hBridge23 : ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH4) = N3.frac (68593854074001581383962661734339858402904326900) (29776163532214778530104223152268030561290217753451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29776163532214778530104223152268030561290217753451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208433144725503449710729562065876213929031524274157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29776163532214778530104223152268030561290217753451 + (68593854074001581383962661734339858402904326900 : Int) * 7) * (208433144725503449710729562065876213929031524274157 : Int) = (30256320510732789599791961784408409570110548041751 : Int) * 7 * 29776163532214778530104223152268030561290217753451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH4)) = N3.frac (30256320510732789599791961784408409570110548041751) (208433144725503449710729562065876213929031524274157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208433144725503449710729562065876213929031524274157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208433144725503449710729562065876213929031524274157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30256320510732789599791961784408409570110548041751 : Int) * 208433144725503449710729562065876213929031524274157 = (30256320510732789599791961784408409570110548041751 : Int) * 208433144725503449710729562065876213929031524274157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH4)) = q11EdgeS002G022082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 3 2 q11EdgeS002G022082P08LogH4 q11EdgeS002G022082P08LogH3 q11EdgeS002G022082P08LogH4_exact hBridge32
theorem q11EdgeS002G022082P08LogH2_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 2 4 = q11EdgeS002G022082P08LogH2 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH2 = N3.frac (348005180049021801749568854778237834871735560345803014449628690189635954272) (1714647352410296309560374912962778065855214161447817780009632393576072871985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P08LogH3 = N3.frac (30256320510732789599791961784408409570110548041751) (208433144725503449710729562065876213929031524274157) := rfl
  have hInt19 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208433144725503449710729562065876213929031524274157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342929470482059261912074982592555613171042832289563556001926478715214574397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33551400046559126382225 : Int) * (30256320510732789599791961784408409570110548041751 : Int) * (342929470482059261912074982592555613171042832289563556001926478715214574397 : Int) = (1015141913392507967498774437136444340138545611247891689540442294884275975 : Int) * 1645273216664658033010321 * 208433144725503449710729562065876213929031524274157 := rfl
  have hBridge23 : ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH3) = N3.frac (1015141913392507967498774437136444340138545611247891689540442294884275975) (342929470482059261912074982592555613171042832289563556001926478715214574397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342929470482059261912074982592555613171042832289563556001926478715214574397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1714647352410296309560374912962778065855214161447817780009632393576072871985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342929470482059261912074982592555613171042832289563556001926478715214574397 + (1015141913392507967498774437136444340138545611247891689540442294884275975 : Int) * 5) * (1714647352410296309560374912962778065855214161447817780009632393576072871985 : Int) = (348005180049021801749568854778237834871735560345803014449628690189635954272 : Int) * 5 * 342929470482059261912074982592555613171042832289563556001926478715214574397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH3)) = N3.frac (348005180049021801749568854778237834871735560345803014449628690189635954272) (1714647352410296309560374912962778065855214161447817780009632393576072871985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1714647352410296309560374912962778065855214161447817780009632393576072871985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1714647352410296309560374912962778065855214161447817780009632393576072871985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348005180049021801749568854778237834871735560345803014449628690189635954272 : Int) * 1714647352410296309560374912962778065855214161447817780009632393576072871985 = (348005180049021801749568854778237834871735560345803014449628690189635954272 : Int) * 1714647352410296309560374912962778065855214161447817780009632393576072871985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH3)) = q11EdgeS002G022082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 2 3 q11EdgeS002G022082P08LogH3 q11EdgeS002G022082P08LogH2 q11EdgeS002G022082P08LogH3_exact hBridge32
theorem q11EdgeS002G022082P08LogH1_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 1 5 = q11EdgeS002G022082P08LogH1 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH1 = N3.frac (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557) (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P08LogH2 = N3.frac (348005180049021801749568854778237834871735560345803014449628690189635954272) (1714647352410296309560374912962778065855214161447817780009632393576072871985) := rfl
  have hInt19 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1714647352410296309560374912962778065855214161447817780009632393576072871985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (564212672989125539460542361719954901861445378943510862971554212464123013963190220130461910723351437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33551400046559126382225 : Int) * (348005180049021801749568854778237834871735560345803014449628690189635954272 : Int) * (564212672989125539460542361719954901861445378943510862971554212464123013963190220130461910723351437 : Int) = (2335212202819913447758371332569824764388036281751692297135048542028638358785026239362777778723040 : Int) * 1645273216664658033010321 * 1714647352410296309560374912962778065855214161447817780009632393576072871985 := rfl
  have hBridge23 : ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH2) = N3.frac (2335212202819913447758371332569824764388036281751692297135048542028638358785026239362777778723040) (564212672989125539460542361719954901861445378943510862971554212464123013963190220130461910723351437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (564212672989125539460542361719954901861445378943510862971554212464123013963190220130461910723351437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 564212672989125539460542361719954901861445378943510862971554212464123013963190220130461910723351437 + (2335212202819913447758371332569824764388036281751692297135048542028638358785026239362777778723040 : Int) * 3) * (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 : Int) = (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557 : Int) * 3 * 564212672989125539460542361719954901861445378943510862971554212464123013963190220130461910723351437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH2)) = N3.frac (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557) (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557 : Int) * 1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 = (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557 : Int) * 1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH2)) = q11EdgeS002G022082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 1 4 q11EdgeS002G022082P08LogH2 q11EdgeS002G022082P08LogH1 q11EdgeS002G022082P08LogH2_exact hBridge32
theorem q11EdgeS002G022082P08LogH0_exact : hsum (q11EdgeS002G022082P08LogY ^ 2) 0 6 = q11EdgeS002G022082P08LogH0 := by
  have hBridge1 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt2 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge6 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge8 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P08LogH0 = N3.frac (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052) (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P08LogH1 = N3.frac (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557) (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311) := rfl
  have hInt19 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33551400046559126382225 : Int) * (571218309597585279803817475717664376154609487788765939862959358090208929039545298848550244059520557 : Int) * (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) = (6388391339742616075068234126287290418689525179958042117722106951892281570699399226431535037492035199671628716201142299775 : Int) * 1645273216664658033010321 * 1692638018967376618381627085159864705584336136830532588914662637392369041889570660391385732170054311 := rfl
  have hBridge23 : ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH1) = N3.frac (6388391339742616075068234126287290418689525179958042117722106951892281570699399226431535037492035199671628716201142299775) (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 + (6388391339742616075068234126287290418689525179958042117722106951892281570699399226431535037492035199671628716201142299775 : Int) * 1) * (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) = (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052 : Int) * 1 * 928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH1)) = N3.frac (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052) (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052 : Int) * 928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 = (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052 : Int) * 928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P08LogY ^ 2) * q11EdgeS002G022082P08LogH1)) = q11EdgeS002G022082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 0 5 q11EdgeS002G022082P08LogH1 q11EdgeS002G022082P08LogH0 q11EdgeS002G022082P08LogH1_exact hBridge32
theorem q11EdgeS002G022082P08LogP0_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P08LogP0 := by
  have hBridge1 : q11EdgeS002G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P08LogP1_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P08LogP1 := by
  have hBridge1 : q11EdgeS002G022082P08LogP1 = N3.frac (33551400046559126382225) (1645273216664658033010321) := rfl
  have hBridge2 : q11EdgeS002G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt4 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge8 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge10 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33551400046559126382225 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1 * 1645273216664658033010321 := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogP0 * (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33551400046559126382225 : Int) * 1645273216664658033010321 = (33551400046559126382225 : Int) * 1645273216664658033010321 := rfl
  have hBridge19 : (q11EdgeS002G022082P08LogP0 * (q11EdgeS002G022082P08LogY ^ 2)) = q11EdgeS002G022082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 0 q11EdgeS002G022082P08LogP0 q11EdgeS002G022082P08LogP1 q11EdgeS002G022082P08LogP0_exact hBridge19
theorem q11EdgeS002G022082P08LogP2_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P08LogP2 := by
  have hBridge1 : q11EdgeS002G022082P08LogP2 = N3.frac (1125696445084247747968919979476000016795950625) (2706923957474070775464020286569820960117292523041) := rfl
  have hBridge2 : q11EdgeS002G022082P08LogP1 = N3.frac (33551400046559126382225) (1645273216664658033010321) := rfl
  have hBridge3 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt4 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge8 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge10 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge9.trans hBridge8
  have hInt11 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2706923957474070775464020286569820960117292523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33551400046559126382225 : Int) * (33551400046559126382225 : Int) * (2706923957474070775464020286569820960117292523041 : Int) = (1125696445084247747968919979476000016795950625 : Int) * 1645273216664658033010321 * 1645273216664658033010321 := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogP1 * (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (1125696445084247747968919979476000016795950625) (2706923957474070775464020286569820960117292523041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2706923957474070775464020286569820960117292523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2706923957474070775464020286569820960117292523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125696445084247747968919979476000016795950625 : Int) * 2706923957474070775464020286569820960117292523041 = (1125696445084247747968919979476000016795950625 : Int) * 2706923957474070775464020286569820960117292523041 := rfl
  have hBridge19 : (q11EdgeS002G022082P08LogP1 * (q11EdgeS002G022082P08LogY ^ 2)) = q11EdgeS002G022082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 1 q11EdgeS002G022082P08LogP1 q11EdgeS002G022082P08LogP2 q11EdgeS002G022082P08LogP1_exact hBridge19
theorem q11EdgeS002G022082P08LogP3_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P08LogP3 := by
  have hBridge1 : q11EdgeS002G022082P08LogP3 = N3.frac (37768691760011072945903317034618851839288595712843887858985977640625) (4453629486779990414442532241461761210013543276487838389635408814483306161) := rfl
  have hBridge2 : q11EdgeS002G022082P08LogP2 = N3.frac (1125696445084247747968919979476000016795950625) (2706923957474070775464020286569820960117292523041) := rfl
  have hBridge3 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt4 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge8 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge10 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge9.trans hBridge8
  have hInt11 : (2706923957474070775464020286569820960117292523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4453629486779990414442532241461761210013543276487838389635408814483306161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1125696445084247747968919979476000016795950625 : Int) * (33551400046559126382225 : Int) * (4453629486779990414442532241461761210013543276487838389635408814483306161 : Int) = (37768691760011072945903317034618851839288595712843887858985977640625 : Int) * 2706923957474070775464020286569820960117292523041 * 1645273216664658033010321 := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogP2 * (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (37768691760011072945903317034618851839288595712843887858985977640625) (4453629486779990414442532241461761210013543276487838389635408814483306161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4453629486779990414442532241461761210013543276487838389635408814483306161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4453629486779990414442532241461761210013543276487838389635408814483306161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37768691760011072945903317034618851839288595712843887858985977640625 : Int) * 4453629486779990414442532241461761210013543276487838389635408814483306161 = (37768691760011072945903317034618851839288595712843887858985977640625 : Int) * 4453629486779990414442532241461761210013543276487838389635408814483306161 := rfl
  have hBridge19 : (q11EdgeS002G022082P08LogP2 * (q11EdgeS002G022082P08LogY ^ 2)) = q11EdgeS002G022082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 2 q11EdgeS002G022082P08LogP2 q11EdgeS002G022082P08LogP3 q11EdgeS002G022082P08LogP2_exact hBridge19
theorem q11EdgeS002G022082P08LogP4_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P08LogP4 := by
  have hBridge1 : q11EdgeS002G022082P08LogP4 = N3.frac (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625) (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681) := rfl
  have hBridge2 : q11EdgeS002G022082P08LogP3 = N3.frac (37768691760011072945903317034618851839288595712843887858985977640625) (4453629486779990414442532241461761210013543276487838389635408814483306161) := rfl
  have hBridge3 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt4 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge8 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge10 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge9.trans hBridge8
  have hInt11 : (4453629486779990414442532241461761210013543276487838389635408814483306161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37768691760011072945903317034618851839288595712843887858985977640625 : Int) * (33551400046559126382225 : Int) * (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 : Int) = (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625 : Int) * 4453629486779990414442532241461761210013543276487838389635408814483306161 * 1645273216664658033010321 := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogP3 * (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625) (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625 : Int) * 7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 = (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625 : Int) * 7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 := rfl
  have hBridge19 : (q11EdgeS002G022082P08LogP3 * (q11EdgeS002G022082P08LogY ^ 2)) = q11EdgeS002G022082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 3 q11EdgeS002G022082P08LogP3 q11EdgeS002G022082P08LogP4 q11EdgeS002G022082P08LogP3_exact hBridge19
theorem q11EdgeS002G022082P08LogP5_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P08LogP5 := by
  have hBridge1 : q11EdgeS002G022082P08LogP5 = N3.frac (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625) (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601) := rfl
  have hBridge2 : q11EdgeS002G022082P08LogP4 = N3.frac (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625) (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681) := rfl
  have hBridge3 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt4 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge8 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge10 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge9.trans hBridge8
  have hInt11 : (7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1267192486475312805782836065809047023981368228517870541541424019709819027103957397437890625 : Int) * (33551400046559126382225 : Int) * (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 : Int) = (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625 : Int) * 7327437311547084928058991710648764959239550375889751467163041720313285895625847014681323515887681 * 1645273216664658033010321 := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogP4 * (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625) (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625 : Int) * 12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 = (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625 : Int) * 12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 := rfl
  have hBridge19 : (q11EdgeS002G022082P08LogP4 * (q11EdgeS002G022082P08LogY ^ 2)) = q11EdgeS002G022082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 4 q11EdgeS002G022082P08LogP4 q11EdgeS002G022082P08LogP5 q11EdgeS002G022082P08LogP4_exact hBridge19
theorem q11EdgeS002G022082P08LogP6_exact : (q11EdgeS002G022082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P08LogP6 := by
  have hBridge1 : q11EdgeS002G022082P08LogP6 = N3.frac (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625) (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921) := rfl
  have hBridge2 : q11EdgeS002G022082P08LogP5 = N3.frac (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625) (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601) := rfl
  have hBridge3 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hInt4 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge8 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge10 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge9.trans hBridge8
  have hInt11 : (12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42516082049727185200352278935268690536100705565631025432711732795450484999742459678113788716377943019291494140625 : Int) * (33551400046559126382225 : Int) * (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 : Int) = (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625 : Int) * 12055636355477706425512066065156548372821774086467230889607660281975021938036732151317412560586716990597172242398949755601 * 1645273216664658033010321 := rfl
  have hBridge15 : (q11EdgeS002G022082P08LogP5 * (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625) (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625 : Int) * 19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 = (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625 : Int) * 19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 := rfl
  have hBridge19 : (q11EdgeS002G022082P08LogP5 * (q11EdgeS002G022082P08LogY ^ 2)) = q11EdgeS002G022082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08LogY ^ 2) 5 q11EdgeS002G022082P08LogP5 q11EdgeS002G022082P08LogP6 q11EdgeS002G022082P08LogP5_exact hBridge19
def q11EdgeS002G022082P08LogPositive : QI := ⟨((316187488871 : Rat) / 1099511627776), ((316187488919 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P08LogPositive_exact : logPos q11EdgeS002G022082P08LogArgument q11EdgeS002G022082P08LogK = q11EdgeS002G022082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P08LogArgument q11EdgeS002G022082P08LogK q11EdgeS002G022082P08LogDown q11EdgeS002G022082P08LogUp q11EdgeS002G022082P08LogY q11EdgeS002G022082P08LogH0 q11EdgeS002G022082P08LogP6 q11EdgeS002G022082P08LogPositive
    q11EdgeS002G022082P08LogDown_exact q11EdgeS002G022082P08LogUp_exact q11EdgeS002G022082P08LogY_exact q11EdgeS002G022082P08LogH0_exact q11EdgeS002G022082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P08LogDown = N3.frac (732926226473) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G022082P08LogUp = N3.frac (1465852452947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P08LogY = N3.frac (183170412585) (1282682040361) := rfl
  have hBridge7 : q11EdgeS002G022082P08LogH0 = N3.frac (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052) (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277) := rfl
  have hBridge8 : q11EdgeS002G022082P08LogP6 = N3.frac (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625) (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732926226473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732926226472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282682040361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282682040360 rfl
  have hInt15 : (0 : Int) * 1282682040361 ≤ (183170412585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183170412585 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G022082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183170412585 : Int) * (934672390711526010839497321143341515125966129837934820617511948663968970799527774877872302202669243475653891380920273481052 : Int) * (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) = (171204327438438541120429906527828109251182234249150200276847628112946535904987319847546867581406729615725342686903941890515329019839420 : Int) * 1282682040361 * 928283999371783394764429087017054224707276604657976778499789841712076689228828375651440767165177208275982262664719131181277 := rfl
  have hBridge21 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0) = N3.frac (171204327438438541120429906527828109251182234249150200276847628112946535904987319847546867581406729615725342686903941890515329019839420) (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (171204327438438541120429906527828109251182234249150200276847628112946535904987319847546867581406729615725342686903941890515329019839420 : Int) * (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) = (342408654876877082240859813055656218502364468498300400553695256225893071809974639695093735162813459231450685373807883781030658039678840 : Int) * 1 * 1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) = N3.frac (342408654876877082240859813055656218502364468498300400553695256225893071809974639695093735162813459231450685373807883781030658039678840) (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25441761751067724146390597957002095468489000918880170156508017079061116372310509966998891165611464693010964747109024029885165970671122602296371219773500249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183170412585 : Int) * (1426474077262728318961395194294284306191899835273108325983292799167426187340312587249447747468463899067718441283338001970312441650390625 : Int) * (25441761751067724146390597957002095468489000918880170156508017079061116372310509966998891165611464693010964747109024029885165970671122602296371219773500249481 : Int) = (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * 1282682040361 * 19834815605516200813725628732781776141462758558474954803996911342750407090425631130966204475220269613704458991693463123475109843353390953260557921 := rfl
  have hBridge31 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) = N3.frac (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625) (25441761751067724146390597957002095468489000918880170156508017079061116372310509966998891165611464693010964747109024029885165970671122602296371219773500249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282682040361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (183170412585 : Int) * (183170412585 : Int) * (1645273216664658033010321 : Int) = (33551400046559126382225 : Int) * 1282682040361 * 1282682040361 := rfl
  have hBridge36 : (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) = N3.frac (33551400046559126382225) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G022082P08LogY ^ 2) = (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogY) := pow_two q11EdgeS002G022082P08LogY
  have hBridge38 : (q11EdgeS002G022082P08LogY ^ 2) = N3.frac (33551400046559126382225) (1645273216664658033010321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1645273216664658033010321 - (33551400046559126382225 : Int) * 1) * (1645273216664658033010321 : Int) = (1611721816618098906628096 : Int) * 1 * 1645273216664658033010321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2)) = N3.frac (1611721816618098906628096) (1645273216664658033010321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25441761751067724146390597957002095468489000918880170156508017079061116372310509966998891165611464693010964747109024029885165970671122602296371219773500249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1645273216664658033010321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24922938057985444306154986237447666697584396766580721662372293666718922078100356990681526503693027302321538859759321917144898648660972996230033121645487456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1611721816618098906628096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * 1645273216664658033010321 * (24922938057985444306154986237447666697584396766580721662372293666718922078100356990681526503693027302321538859759321917144898648660972996230033121645487456256 : Int) = (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * 25441761751067724146390597957002095468489000918880170156508017079061116372310509966998891165611464693010964747109024029885165970671122602296371219773500249481 * (1611721816618098906628096 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))) = N3.frac (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625) (24922938057985444306154986237447666697584396766580721662372293666718922078100356990681526503693027302321538859759321917144898648660972996230033121645487456256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24922938057985444306154986237447666697584396766580721662372293666718922078100356990681526503693027302321538859759321917144898648660972996230033121645487456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * (12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 : Int) = (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * 1 * 24922938057985444306154986237447666697584396766580721662372293666718922078100356990681526503693027302321538859759321917144898648660972996230033121645487456256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2)))) = N3.frac (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625) (12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G022082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G022082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G022082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465852452947 : Int) * 549755813888 - (732926226473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G022082P08LogUp - q11EdgeS002G022082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465852452946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732926226473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1465852452946 : Int) = (1 : Int) * 1099511627776 * (732926226473 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G022082P08LogUp - q11EdgeS002G022082P08LogDown) / q11EdgeS002G022082P08LogDown) = N3.frac (1) (1465852452946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((342408654876877082240859813055656218502364468498300400553695256225893071809974639695093735162813459231450685373807883781030658039678840 : Int) * 12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 - (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * 1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997) * (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 : Int) = (5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555 : Int) * 1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 * 12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) = N3.frac (5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555) (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G022082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555 : Int) * 1 + (0 : Int) * 19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344) * (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 : Int) = (5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555 : Int) * 19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogK : Rat) * L2.lo)) = N3.frac (5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555) (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((342408654876877082240859813055656218502364468498300400553695256225893071809974639695093735162813459231450685373807883781030658039678840 : Int) * 12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 + (261287845274021113626922236426120294272460763011968788225758417840356999227658560409350154217197421668411783744482118706911672858460789107666015625 : Int) * 1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997) * (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) = (39419107093154166483543855322937374340154778406380596900450312207804128913113834521254634210336580749765885113993674849376287750573429109992302093572837649635 : Int) * 1190693214348668367007777026280331528151304533226294010800268190776947753234539292502083415776764635419570783866227368032591598521520997 * 12461469028992722153077493118723833348792198383290360831186146833359461039050178495340763251846513651160769429879660958572449324330486498115016560822743728128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) = N3.frac (39419107093154166483543855322937374340154778406380596900450312207804128913113834521254634210336580749765885113993674849376287750573429109992302093572837649635) (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465852452946 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((39419107093154166483543855322937374340154778406380596900450312207804128913113834521254634210336580749765885113993674849376287750573429109992302093572837649635 : Int) * 1465852452946 + (1 : Int) * 137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408) * (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) = (39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683 : Int) * 137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 * 1465852452946 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogUp - q11EdgeS002G022082P08LogDown) / q11EdgeS002G022082P08LogDown)) = N3.frac (39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683) (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G022082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683 : Int) * 1 + (0 : Int) * 137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408) * (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Int) = (39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683 : Int) * 137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogUp - q11EdgeS002G022082P08LogDown) / q11EdgeS002G022082P08LogDown)) + ((q11EdgeS002G022082P08LogK : Rat) * L2.hi)) = N3.frac (39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683) (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (316187488871 : Int) * 19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 ≤ (5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2803441928953470794468938731948422893653771151080103901189134764665877687969187947993247712799115644216003439557720685610565200470654787913827613832753709056 rfl
  have hInt114 : (5631301012486547698216484403306440734111447418912351444883856980976777674375140076892306554475839622426791691041230800999668734145910329586594961886312186555 : Int) * 1099511627776 < ((316187488871 : Int)+1) * 19582308474131420526264632043708880976673454602313424163292516452422010204221709064106913681473092880395494818382324363470991795376478782752168881292883001344 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16778866545177949731795693311760458083019683451233320262103381687756132516252521116113665968673977236179491378824603677860426594905823994838341267460129292287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogK : Rat) * L2.lo))) = N3.frac (316187488871) 1099511627776 := root129_rdn_cert (316187488871 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((316187488919 : Int)-1) * 137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 < (39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221690175251009188642098055568748527897581016060057722832781952924372689644033150477614540329540517362619199467648538196634577493736270450011220563632062463 rfl
  have hInt118 : (39419107093247679414564594039782140103913117267024209358689278665288340527603728545132906657951180544648174019974317953468859745720403039643032052599897107683 : Int) * 1099511627776 ≤ (316187488919 : Int) * 137076159318919943683852424305962166836714182216193969143047615166954071429551963448748395770311650162768463728676270544296942567635351479265182169050181009408 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136854469143668934495210326250393418308816601200133911420214833214029698739907930298270781229982109645405844529208622006100307990141615208815170948486548946944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogUp - q11EdgeS002G022082P08LogDown) / q11EdgeS002G022082P08LogDown)) + ((q11EdgeS002G022082P08LogK : Rat) * L2.hi))) = N3.frac (316187488919) 1099511627776 := root129_rup_cert (316187488919 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G022082P08LogPositive.lo = N3.frac (316187488871) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G022082P08LogPositive.hi = N3.frac (316187488919) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (316187488871 : Int) * 1099511627776 = (316187488871 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogK : Rat) * L2.lo))) = q11EdgeS002G022082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (316187488919 : Int) * 1099511627776 = (316187488919 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P08LogY * q11EdgeS002G022082P08LogP6) / ((1 : Rat) - (q11EdgeS002G022082P08LogY ^ 2))))) + ((q11EdgeS002G022082P08LogUp - q11EdgeS002G022082P08LogDown) / q11EdgeS002G022082P08LogDown)) + ((q11EdgeS002G022082P08LogK : Rat) * L2.hi))) = q11EdgeS002G022082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G022082P08LogValue : QI := ⟨((316187488871 : Rat) / 1099511627776), ((316187488919 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P08LogValue_exact : logI q11EdgeS002G022082P08LogArgument = q11EdgeS002G022082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P08LogArgument q11EdgeS002G022082P08LogK q11EdgeS002G022082P08LogPositive q11EdgeS002G022082P08LogValue q11EdgeS002G022082P08LogK_exact q11EdgeS002G022082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P08LogArgument = N3.frac (33744604496216021743224350305888861430983921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (33744604496216021743224350305888861430983921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33744604496216021743224350305888861430983920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P08LogPositive.lo = N3.frac (316187488871) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082P08LogPositive.hi = N3.frac (316187488919) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082P08LogValue.lo = N3.frac (316187488871) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082P08LogValue.hi = N3.frac (316187488919) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316187488871 : Int) * 1099511627776 = (316187488871 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082P08LogPositive.lo = q11EdgeS002G022082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316187488919 : Int) * 1099511627776 = (316187488919 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082P08LogPositive.hi = q11EdgeS002G022082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P08AtanMagnitude : Rat := ((5738551009246623260839 : Rat) / 902018187450000000000)
def q11EdgeS002G022082P08AtanReduced : Rat := ((902018187450000000000 : Rat) / 5738551009246623260839)
def q11EdgeS002G022082P08AtanRatio : Rat := ((-2130478259446623260839 : Rat) / 23856222224436493043356)
def q11EdgeS002G022082P08AtanDown : Rat := ((-3068494035 : Rat) / 34359738368)
def q11EdgeS002G022082P08AtanUp : Rat := ((-98191809119 : Rat) / 1099511627776)
def q11EdgeS002G022082P08AtanIndex : Nat := 1
theorem q11EdgeS002G022082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P08AtanArgument = q11EdgeS002G022082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P08AtanArgument = N3.frac (5738551009246623260839) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (5738551009246623260839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5738551009246623260839 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P08AtanMagnitude = N3.frac (5738551009246623260839) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5738551009246623260839 : Int) * 902018187450000000000 = (5738551009246623260839 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P08AtanArgument = q11EdgeS002G022082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P08AtanMagnitude = q11EdgeS002G022082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P08AtanMagnitude = N3.frac (5738551009246623260839) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (5738551009246623260839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4836532821796623260838 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (5738551009246623260839 : Int) = (902018187450000000000 : Int) * 1 * (5738551009246623260839 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P08AtanMagnitude) = N3.frac (902018187450000000000) (5738551009246623260839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P08AtanReduced = N3.frac (902018187450000000000) (5738551009246623260839) := rfl
  have hInt14 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 5738551009246623260839 = (902018187450000000000 : Int) * 5738551009246623260839 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P08AtanMagnitude) = q11EdgeS002G022082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P08AtanIndex_exact : atIdx q11EdgeS002G022082P08AtanReduced = q11EdgeS002G022082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P08AtanReduced = N3.frac (902018187450000000000) (5738551009246623260839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5738551009246623260839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5738551009246623260838 rfl
  have hInt12 : (1 : Int) * 5738551009246623260839 ≤ (902018187450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1477594490353376739161 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G022082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5738551009246623260839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5738551009246623260838 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (902018187450000000000 : Int) * 8 < (3 : Int) * 5738551009246623260839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9999507528139869782516 rfl
  have hBridge25 : q11EdgeS002G022082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G022082P08AtanIndex]
theorem q11EdgeS002G022082P08AtanRatio_exact : (q11EdgeS002G022082P08AtanReduced - (q11EdgeS002G022082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P08AtanReduced * ((q11EdgeS002G022082P08AtanIndex : Rat) / 4)) = q11EdgeS002G022082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P08AtanReduced = N3.frac (902018187450000000000) (5738551009246623260839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G022082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G022082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G022082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22954204036986493043356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 4 - (1 : Int) * 5738551009246623260839) * (22954204036986493043356 : Int) = (-2130478259446623260839 : Int) * 5738551009246623260839 * 4 := rfl
  have hBridge16 : (q11EdgeS002G022082P08AtanReduced - ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2130478259446623260839) (22954204036986493043356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (1 : Int) * (5738551009246623260839 : Int) = (225504546862500000000 : Int) * 5738551009246623260839 * 4 := rfl
  have hBridge22 : (q11EdgeS002G022082P08AtanReduced * ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (225504546862500000000) (5738551009246623260839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5738551009246623260839 + (225504546862500000000 : Int) * 1) * (5738551009246623260839 : Int) = (5964055556109123260839 : Int) * 1 * 5738551009246623260839 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P08AtanReduced * ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5964055556109123260839) (5738551009246623260839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22954204036986493043356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5738551009246623260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23856222224436493043356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5964055556109123260839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2130478259446623260839 : Int) * 5738551009246623260839 * (23856222224436493043356 : Int) = (-2130478259446623260839 : Int) * 22954204036986493043356 * (5964055556109123260839 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P08AtanReduced - ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P08AtanReduced * ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2130478259446623260839) (23856222224436493043356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P08AtanRatio = N3.frac (-2130478259446623260839) (23856222224436493043356) := rfl
  have hInt35 : (23856222224436493043356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23856222224436493043356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2130478259446623260839 : Int) * 23856222224436493043356 = (-2130478259446623260839 : Int) * 23856222224436493043356 := rfl
  have hBridge38 : ((q11EdgeS002G022082P08AtanReduced - ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P08AtanReduced * ((q11EdgeS002G022082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P08AtanDown_exact : rdn q11EdgeS002G022082P08AtanRatio = q11EdgeS002G022082P08AtanDown := by
  have hBridge1 : q11EdgeS002G022082P08AtanRatio = N3.frac (-2130478259446623260839) (23856222224436493043356) := rfl
  have hInt2 : 0 < (23856222224436493043356 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98191809120 : Int) * 23856222224436493043356 ≤ (-2130478259446623260839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633933963706310742656 rfl
  have hInt4 : (-2130478259446623260839 : Int) * 1099511627776 < ((-98191809120 : Int)+1) * 23856222224436493043356 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23222288260730182300699 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P08AtanRatio) = N3.frac (-98191809120) 1099511627776 := root129_rdn_cert (-98191809120 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98191809120 : Int) * 34359738368 = (-3068494035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P08AtanRatio) = q11EdgeS002G022082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P08AtanUp_exact : rup q11EdgeS002G022082P08AtanRatio = q11EdgeS002G022082P08AtanUp := by
  have hBridge1 : q11EdgeS002G022082P08AtanRatio = N3.frac (-2130478259446623260839) (23856222224436493043356) := rfl
  have hInt2 : 0 < (23856222224436493043356 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98191809119 : Int)-1) * 23856222224436493043356 < (-2130478259446623260839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633933963706310742655 rfl
  have hInt4 : (-2130478259446623260839 : Int) * 1099511627776 ≤ (-98191809119 : Int) * 23856222224436493043356 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23222288260730182300700 rfl
  have hBridge5 : (rup q11EdgeS002G022082P08AtanRatio) = N3.frac (-98191809119) 1099511627776 := root129_rup_cert (-98191809119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P08AtanUp = N3.frac (-98191809119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98191809119 : Int) * 1099511627776 = (-98191809119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P08AtanRatio) = q11EdgeS002G022082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P08AtanH0 : Rat := ((176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273 : Rat) / (77 * 2 ^ 350))
def q11EdgeS002G022082P08AtanH1 : Rat := ((148873757367386599002854498423790529349942380795162650559349958938814565109812875625397 : Rat) / (231 * 2 ^ 280))
def q11EdgeS002G022082P08AtanH2 : Rat := ((125986506055031418353506527892109144556455626300691689985556889973 : Rat) / (385 * 2 ^ 210))
def q11EdgeS002G022082P08AtanH3 : Rat := ((15237278972657821490286290366239750464942711 : Rat) / (77 * 2 ^ 140))
def q11EdgeS002G022082P08AtanH4 : Rat := ((12901766927106049106639 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G022082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P08AtanP1 : Rat := ((9415655642830581225 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G022082P08AtanP2 : Rat := ((88654571184367365759310908071322500625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G022082P08AtanP3 : Rat := ((834740913434814031948494913116282550593071206189175765625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G022082P08AtanP4 : Rat := ((7859632991884060469574921178394595641400191876980575675885534095403125390625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G022082P08AtanP5 : Rat := ((74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G022082P08AtanP6 : Rat := ((696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G022082P08AtanH6_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 6 0 = q11EdgeS002G022082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P08AtanH5_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 5 1 = q11EdgeS002G022082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9415655642830581225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH6)) = q11EdgeS002G022082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P08AtanDown ^ 2) 5 0 q11EdgeS002G022082P08AtanH6 q11EdgeS002G022082P08AtanH5 q11EdgeS002G022082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bcc76d59d9b62da6 : q11EdgeS002G022082P08AtanH4 = N3.frac (12901766927106049106639) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanH4_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 4 2 = q11EdgeS002G022082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH4 = N3.frac (12901766927106049106639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_bcc76d59d9b62da6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9415655642830581225 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-9415655642830581225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH5) = N3.frac (-9415655642830581225) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-9415655642830581225 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12901766927106049106639 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH5)) = N3.frac (12901766927106049106639) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12901766927106049106639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12901766927106049106639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH5)) = q11EdgeS002G022082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P08AtanDown ^ 2) 4 1 q11EdgeS002G022082P08AtanH5 q11EdgeS002G022082P08AtanH4 q11EdgeS002G022082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2cb58ed57f338819 : q11EdgeS002G022082P08AtanH3 = N3.frac (15237278972657821490286290366239750464942711) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanH3_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 3 3 = q11EdgeS002G022082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH3 = N3.frac (15237278972657821490286290366239750464942711) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_2cb58ed57f338819
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P08AtanH4 = N3.frac (12901766927106049106639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_bcc76d59d9b62da6
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9415655642830581225 : Int) * (12901766927106049106639 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-13497621618854559931359420886571152916975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH4) = N3.frac (-13497621618854559931359420886571152916975) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-13497621618854559931359420886571152916975 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15237278972657821490286290366239750464942711 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH4)) = N3.frac (15237278972657821490286290366239750464942711) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15237278972657821490286290366239750464942711 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15237278972657821490286290366239750464942711 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH4)) = q11EdgeS002G022082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P08AtanDown ^ 2) 3 2 q11EdgeS002G022082P08AtanH4 q11EdgeS002G022082P08AtanH3 q11EdgeS002G022082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d015a05be76ac662 : q11EdgeS002G022082P08AtanH2 = N3.frac (125986506055031418353506527892109144556455626300691689985556889973) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanH2_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 2 4 = q11EdgeS002G022082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH2 = N3.frac (125986506055031418353506527892109144556455626300691689985556889973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d015a05be76ac662
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P08AtanH3 = N3.frac (15237278972657821490286290366239750464942711) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_2cb58ed57f338819
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9415655642830581225 : Int) * (15237278972657821490286290366239750464942711 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-143468971740289378485219832961368865443007070618791898457200975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH3) = N3.frac (-143468971740289378485219832961368865443007070618791898457200975) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-143468971740289378485219832961368865443007070618791898457200975 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (125986506055031418353506527892109144556455626300691689985556889973 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH3)) = N3.frac (125986506055031418353506527892109144556455626300691689985556889973) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (125986506055031418353506527892109144556455626300691689985556889973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (125986506055031418353506527892109144556455626300691689985556889973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH3)) = q11EdgeS002G022082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P08AtanDown ^ 2) 2 3 q11EdgeS002G022082P08AtanH3 q11EdgeS002G022082P08AtanH2 q11EdgeS002G022082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1af6f034fdc58dbb : q11EdgeS002G022082P08AtanH1 = N3.frac (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397) (((231 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanH1_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 1 5 = q11EdgeS002G022082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH1 = N3.frac (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1af6f034fdc58dbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P08AtanH2 = N3.frac (125986506055031418353506527892109144556455626300691689985556889973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d015a05be76ac662
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9415655642830581225 : Int) * (125986506055031418353506527892109144556455626300691689985556889973 : Int) * (((77 * 2 ^ 280 : Nat) : Int) : Int) = (-237249111331513152648022800540142153840981937284030859013198870360354950329392911385 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH2) = N3.frac (-237249111331513152648022800540142153840981937284030859013198870360354950329392911385) (((77 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 280 : Nat) : Int) + (-237249111331513152648022800540142153840981937284030859013198870360354950329392911385 : Int) * 3) * (((231 * 2 ^ 280 : Nat) : Int) : Int) = (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397 : Int) * 3 * ((77 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH2)) = N3.frac (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397) (((231 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397 : Int) * ((231 * 2 ^ 280 : Nat) : Int) = (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397 : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH2)) = q11EdgeS002G022082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P08AtanDown ^ 2) 1 4 q11EdgeS002G022082P08AtanH2 q11EdgeS002G022082P08AtanH1 q11EdgeS002G022082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49aa8f60dfa13a81 : q11EdgeS002G022082P08AtanH0 = N3.frac (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273) (((77 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanH0_exact : hsum (-q11EdgeS002G022082P08AtanDown ^ 2) 0 6 = q11EdgeS002G022082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge8 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (-9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P08AtanH0 = N3.frac (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_49aa8f60dfa13a81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P08AtanH1 = N3.frac (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1af6f034fdc58dbb
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9415655642830581225 : Int) * (148873757367386599002854498423790529349942380795162650559349958938814565109812875625397 : Int) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (-467248011208541481820325089545806024165848025706586417789026855036849838955695417827754726432529627123775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH1) = N3.frac (-467248011208541481820325089545806024165848025706586417789026855036849838955695417827754726432529627123775) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 350 : Nat) : Int) + (-467248011208541481820325089545806024165848025706586417789026855036849838955695417827754726432529627123775 : Int) * 1) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273 : Int) * 1 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH1)) = N3.frac (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273 : Int) * ((77 * 2 ^ 350 : Nat) : Int) = (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273 : Int) * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P08AtanDown ^ 2)) * q11EdgeS002G022082P08AtanH1)) = q11EdgeS002G022082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P08AtanDown ^ 2) 0 5 q11EdgeS002G022082P08AtanH1 q11EdgeS002G022082P08AtanH0 q11EdgeS002G022082P08AtanH1_exact hBridge33
theorem q11EdgeS002G022082P08AtanP0_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec7b4968d17ed797 : q11EdgeS002G022082P08AtanP1 = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanP1_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP1 = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ec7b4968d17ed797
  have hBridge2 : q11EdgeS002G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge10 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9415655642830581225 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08AtanP0 * (q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9415655642830581225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (9415655642830581225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P08AtanP0 * (q11EdgeS002G022082P08AtanDown ^ 2)) = q11EdgeS002G022082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08AtanDown ^ 2) 0 q11EdgeS002G022082P08AtanP0 q11EdgeS002G022082P08AtanP1 q11EdgeS002G022082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15415fec40113b08 : q11EdgeS002G022082P08AtanP2 = N3.frac (88654571184367365759310908071322500625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanP2_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP2 = N3.frac (88654571184367365759310908071322500625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_15415fec40113b08
  have hBridge2 : q11EdgeS002G022082P08AtanP1 = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ec7b4968d17ed797
  have hBridge3 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge10 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9415655642830581225 : Int) * (9415655642830581225 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (88654571184367365759310908071322500625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08AtanP1 * (q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (88654571184367365759310908071322500625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88654571184367365759310908071322500625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (88654571184367365759310908071322500625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P08AtanP1 * (q11EdgeS002G022082P08AtanDown ^ 2)) = q11EdgeS002G022082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08AtanDown ^ 2) 1 q11EdgeS002G022082P08AtanP1 q11EdgeS002G022082P08AtanP2 q11EdgeS002G022082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d6b336a2df15898b : q11EdgeS002G022082P08AtanP3 = N3.frac (834740913434814031948494913116282550593071206189175765625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanP3_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP3 = N3.frac (834740913434814031948494913116282550593071206189175765625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d6b336a2df15898b
  have hBridge2 : q11EdgeS002G022082P08AtanP2 = N3.frac (88654571184367365759310908071322500625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_15415fec40113b08
  have hBridge3 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge10 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88654571184367365759310908071322500625 : Int) * (9415655642830581225 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (834740913434814031948494913116282550593071206189175765625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08AtanP2 * (q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (834740913434814031948494913116282550593071206189175765625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834740913434814031948494913116282550593071206189175765625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (834740913434814031948494913116282550593071206189175765625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P08AtanP2 * (q11EdgeS002G022082P08AtanDown ^ 2)) = q11EdgeS002G022082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08AtanDown ^ 2) 2 q11EdgeS002G022082P08AtanP2 q11EdgeS002G022082P08AtanP3 q11EdgeS002G022082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4716a2ebaaee9bd8 : q11EdgeS002G022082P08AtanP4 = N3.frac (7859632991884060469574921178394595641400191876980575675885534095403125390625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanP4_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP4 = N3.frac (7859632991884060469574921178394595641400191876980575675885534095403125390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4716a2ebaaee9bd8
  have hBridge2 : q11EdgeS002G022082P08AtanP3 = N3.frac (834740913434814031948494913116282550593071206189175765625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d6b336a2df15898b
  have hBridge3 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge10 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834740913434814031948494913116282550593071206189175765625 : Int) * (9415655642830581225 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (7859632991884060469574921178394595641400191876980575675885534095403125390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08AtanP3 * (q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (7859632991884060469574921178394595641400191876980575675885534095403125390625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7859632991884060469574921178394595641400191876980575675885534095403125390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (7859632991884060469574921178394595641400191876980575675885534095403125390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P08AtanP3 * (q11EdgeS002G022082P08AtanDown ^ 2)) = q11EdgeS002G022082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08AtanDown ^ 2) 3 q11EdgeS002G022082P08AtanP3 q11EdgeS002G022082P08AtanP4 q11EdgeS002G022082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ad0c73006f444183 : q11EdgeS002G022082P08AtanP5 = N3.frac (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanP5_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP5 = N3.frac (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ad0c73006f444183
  have hBridge2 : q11EdgeS002G022082P08AtanP4 = N3.frac (7859632991884060469574921178394595641400191876980575675885534095403125390625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4716a2ebaaee9bd8
  have hBridge3 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge10 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7859632991884060469574921178394595641400191876980575675885534095403125390625 : Int) * (9415655642830581225 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08AtanP4 * (q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P08AtanP4 * (q11EdgeS002G022082P08AtanDown ^ 2)) = q11EdgeS002G022082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08AtanDown ^ 2) 4 q11EdgeS002G022082P08AtanP4 q11EdgeS002G022082P08AtanP5 q11EdgeS002G022082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14b4f22406246704 : q11EdgeS002G022082P08AtanP6 = N3.frac (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanP6_exact : (q11EdgeS002G022082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P08AtanP6 = N3.frac (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_14b4f22406246704
  have hBridge2 : q11EdgeS002G022082P08AtanP5 = N3.frac (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ad0c73006f444183
  have hBridge3 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3068494035 : Int) * (-3068494035 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (9415655642830581225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P08AtanDown ^ 2) = (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanDown) := pow_two q11EdgeS002G022082P08AtanDown
  have hBridge10 : (q11EdgeS002G022082P08AtanDown ^ 2) = N3.frac (9415655642830581225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74003597730610557768671753937849976214887752207588559371477168297648013717410929912023916015625 : Int) * (9415655642830581225 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P08AtanP5 * (q11EdgeS002G022082P08AtanDown ^ 2)) = N3.frac (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P08AtanP5 * (q11EdgeS002G022082P08AtanDown ^ 2)) = q11EdgeS002G022082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P08AtanDown ^ 2) 5 q11EdgeS002G022082P08AtanP5 q11EdgeS002G022082P08AtanP6 q11EdgeS002G022082P08AtanP5_exact hBridge19
def q11EdgeS002G022082P08AtanSeries : QI := ⟨((-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535 : Rat) / (1001 * 2 ^ 455)), ((-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017 : Rat) / (1001 * 2 ^ 455))⟩
def q11EdgeS002G022082P08AtanShifted : QI := ⟨((6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773 : Rat) / (477313995361328125 * 2 ^ 455)), ((6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS002G022082P08AtanPositive : QI := ⟨((62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429 : Rat) / (477313995361328125 * 2 ^ 455)), ((62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS002G022082P08AtanValue : QI := ⟨((1555683950001 : Rat) / 1099511627776), ((1555683950003 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9ee56a56ed5f571e : q11EdgeS002G022082P08AtanSeries.lo = N3.frac (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b41bfed795430555 : q11EdgeS002G022082P08AtanSeries.hi = N3.frac (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanSeries_exact : atser q11EdgeS002G022082P08AtanRatio = q11EdgeS002G022082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P08AtanRatio q11EdgeS002G022082P08AtanDown q11EdgeS002G022082P08AtanUp q11EdgeS002G022082P08AtanH0 q11EdgeS002G022082P08AtanP6 q11EdgeS002G022082P08AtanSeries
    q11EdgeS002G022082P08AtanDown_exact q11EdgeS002G022082P08AtanUp_exact q11EdgeS002G022082P08AtanH0_exact q11EdgeS002G022082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P08AtanDown = N3.frac (-3068494035) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G022082P08AtanUp = N3.frac (-98191809119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082P08AtanH0 = N3.frac (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_49aa8f60dfa13a81
  have hBridge7 : q11EdgeS002G022082P08AtanP6 = N3.frac (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_14b4f22406246704
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3068494035 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3068494034 rfl
  have hBridge11 : q11EdgeS002G022082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-3068494035 : Int) * (176132145420026964912212883848714888417169656140251060110005313777756211619857634803563673863047148237582273 : Int) * (((77 * 2 ^ 385 : Nat) : Int) : Int) = (-540460437593105311372279532739929477523775681449361501349977749145348251039730839943943529991445581290781967522241555 : Int) * 34359738368 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanH0) = N3.frac (-540460437593105311372279532739929477523775681449361501349977749145348251039730839943943529991445581290781967522241555) (((77 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G022082P08AtanDown) = N3.frac (3068494035) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3068494035) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3068494035 : Int) * (696792392561987693216858867880389497905871675580861506726776333494679792192625267710838522466171657799804931640625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) = N3.frac (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) / (13 : Rat)) = N3.frac (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-540460437593105311372279532739929477523775681449361501349977749145348251039730839943943529991445581290781967522241555 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanH0) - (((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) / (13 : Rat))) = N3.frac (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-540460437593105311372279532739929477523775681449361501349977749145348251039730839943943529991445581290781967522241555 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (2138103300209837604379341397527828267800812227995328693552225554107595646578110204960986111035661221244762656902840576171875 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (-8294819831371747221808810939192753323839909671091378600954619069216270415602352312611723348134862290818077848005489333901661927151080361785 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanH0) + (((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) / (13 : Rat))) = N3.frac (-8294819831371747221808810939192753323839909671091378600954619069216270415602352312611723348134862290818077848005489333901661927151080361785) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-98191809119 : Int) * 34359738368 - (-3068494035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS002G022082P08AtanUp - q11EdgeS002G022082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-8294819831371747221808810939192753323839909671091378600954619069216270415602352312611723348134862290818077848005489333901661927151080361785 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 455 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanH0) + (((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P08AtanUp - q11EdgeS002G022082P08AtanDown)) = N3.frac (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G022082P08AtanSeries.lo = N3.frac (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9ee56a56ed5f571e
  have hBridge53 : q11EdgeS002G022082P08AtanSeries.hi = N3.frac (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b41bfed795430555
  have hInt54 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanH0) - (((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) / (13 : Rat))) = q11EdgeS002G022082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G022082P08AtanDown * q11EdgeS002G022082P08AtanH0) + (((-q11EdgeS002G022082P08AtanDown) * q11EdgeS002G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P08AtanUp - q11EdgeS002G022082P08AtanDown)) = q11EdgeS002G022082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_da396833c819ccd4 : q11EdgeS002G022082P08AtanShifted.lo = N3.frac (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9fc660e9da4d919 : q11EdgeS002G022082P08AtanShifted.hi = N3.frac (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanShifted_exact : atanS q11EdgeS002G022082P08AtanReduced = q11EdgeS002G022082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P08AtanReduced q11EdgeS002G022082P08AtanRatio q11EdgeS002G022082P08AtanIndex q11EdgeS002G022082P08AtanSeries q11EdgeS002G022082P08AtanShifted
    q11EdgeS002G022082P08AtanIndex_exact q11EdgeS002G022082P08AtanRatio_exact q11EdgeS002G022082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G022082P08AtanSeries.lo = N3.frac (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9ee56a56ed5f571e
  have hBridge9 : q11EdgeS002G022082P08AtanSeries.hi = N3.frac (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b41bfed795430555
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (-8294819831372076489717043254183827742415128956644619926037730349835077458337684882341296377106426282679177339833561027350824964599810830535 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G022082P08AtanSeries.lo) = N3.frac (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (-8294819831287047442639653966706242319252286783300244765735771645151766934761433247392197248016972447662858007988537167087319734298272649017 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G022082P08AtanSeries.hi) = N3.frac (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G022082P08AtanShifted.lo = N3.frac (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_da396833c819ccd4
  have hBridge21 : q11EdgeS002G022082P08AtanShifted.hi = N3.frac (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a9fc660e9da4d919
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G022082P08AtanSeries.lo) = q11EdgeS002G022082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G022082P08AtanSeries.hi) = q11EdgeS002G022082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G022082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_52d86c9668d4b157 : q11EdgeS002G022082P08AtanPositive.lo = N3.frac (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac949b88f3d7fa4c : q11EdgeS002G022082P08AtanPositive.hi = N3.frac (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P08AtanPositive_exact : atanP q11EdgeS002G022082P08AtanMagnitude = q11EdgeS002G022082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P08AtanMagnitude q11EdgeS002G022082P08AtanReduced q11EdgeS002G022082P08AtanShifted q11EdgeS002G022082P08AtanPositive
    q11EdgeS002G022082P08AtanReduced_exact q11EdgeS002G022082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P08AtanMagnitude = N3.frac (5738551009246623260839) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (5738551009246623260839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4836532821796623260838 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P08AtanShifted.lo = N3.frac (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_da396833c819ccd4
  have hBridge24 : q11EdgeS002G022082P08AtanShifted.hi = N3.frac (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a9fc660e9da4d919
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (6923508241810906239392625094192496577378292785271749611097733740533638298556245369143158065330933680303432723560454322171900539364324561511884636110155891 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P08AtanShifted.hi) = N3.frac (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (6923508241770361230130708899462367114894195449905250830724501173124313700037995291213502498874977825288538359328996584955025467343663432890527746921893773 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P08AtanShifted.lo) = N3.frac (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P08AtanPositive.lo = N3.frac (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_52d86c9668d4b157
  have hBridge46 : q11EdgeS002G022082P08AtanPositive.hi = N3.frac (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac949b88f3d7fa4c
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P08AtanShifted.hi) = q11EdgeS002G022082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P08AtanShifted.lo) = q11EdgeS002G022082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P08AtanValue_exact : atanI q11EdgeS002G022082P08AtanArgument = q11EdgeS002G022082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P08AtanArgument q11EdgeS002G022082P08AtanMagnitude q11EdgeS002G022082P08AtanPositive q11EdgeS002G022082P08AtanValue
    q11EdgeS002G022082P08AtanMagnitude_exact q11EdgeS002G022082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P08AtanArgument = N3.frac (5738551009246623260839) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (5738551009246623260839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5738551009246623260839 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P08AtanPositive.lo = N3.frac (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_52d86c9668d4b157
  have hBridge10 : q11EdgeS002G022082P08AtanPositive.hi = N3.frac (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ac949b88f3d7fa4c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1555683950001 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16291130198671892973996377318494733874315242250531064030385976240875675426385192931020009426928504531721130776225404728320873377213721854127209280809467904 rfl
  have hInt13 : (62830966483172230611771261965940012697600479819880707340110233997342688598442367054184039242475857130859835918212649776962072098173319627572457562431852429 : Int) * 1099511627776 < ((1555683950001 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28115947622367077817011504254740894719922733948688014237544424722248099439429707047588220661235394951086686858532434878091976734495462145872790719190532095 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P08AtanPositive.lo) = N3.frac (1555683950001) 1099511627776 := root129_rdn_cert (1555683950001 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1555683950003 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16463761753525885874539264042128861864089222351649485899294283907343230496247636111808628157159773405869186571251871968236126605782533816389287642390331391 rfl
  have hInt17 : (62830966483212775621255213549775337014039616563113384263454656445748108588300269136929313683260887485767771432884927011592986258367769954225878702178660467 : Int) * 1099511627776 ≤ (1555683950003 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27943316067513084916468617531106766730148753847569592368636117055780544369567263866799601931004126076938631063505967638176723505926650183610712357609668608 rfl
  have hBridge18 : (rup q11EdgeS002G022082P08AtanPositive.hi) = N3.frac (1555683950003) 1099511627776 := root129_rup_cert (1555683950003 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P08AtanValue.lo = N3.frac (1555683950001) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082P08AtanValue.hi = N3.frac (1555683950003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1555683950001 : Int) * 1099511627776 = (1555683950001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P08AtanPositive.lo) = q11EdgeS002G022082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1555683950003 : Int) * 1099511627776 = (1555683950003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P08AtanPositive.hi) = q11EdgeS002G022082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P08 : EV := ⟨⟨((-397445342429 : Rat) / 549755813888), ((-794890684829 : Rat) / 1099511627776)⟩, ⟨((316187488871 : Rat) / 2199023255552), ((316187488919 : Rat) / 2199023255552)⟩, ⟨((1555683950001 : Rat) / 1099511627776), ((1555683950003 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082P08AtU_exact : edge q11EdgeS002G022082P08U q11EdgeS002G022082Y = q11EdgeS002G022082P08 := by
  refine q11Edge082_exact q11EdgeS002G022082P08U q11EdgeS002G022082Y q11EdgeS002G022082P08LogArgument q11EdgeS002G022082P08AtanArgument q11EdgeS002G022082P08LogValue q11EdgeS002G022082P08AtanValue q11EdgeS002G022082P08
    q11EdgeS002G022082P08LogArgument_exact q11EdgeS002G022082P08AtanArgument_exact q11EdgeS002G022082P08LogValue_exact q11EdgeS002G022082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P08U = N3.frac (5738551009246623260839) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (5738551009246623260839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5738551009246623260839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P08LogValue.lo = N3.frac (316187488871) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082P08LogValue.hi = N3.frac (316187488919) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316187488871 : Int) * (2199023255552 : Int) = (316187488871 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) = N3.frac (316187488871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316187488919 : Int) * (2199023255552 : Int) = (316187488919 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) = N3.frac (316187488919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P08AtanValue.lo = N3.frac (1555683950001) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082P08AtanValue.hi = N3.frac (1555683950003) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316187488871 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882835766681 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882835766681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5738551009246623260839 : Int) * (-1882835766681 : Int) * (11063353201840088031771869839360000 : Int) = (-10804749089132892227532166808305359 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10804749089132892227532166808305359) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1555683950001 : Int) * (8643244688937568774821773312 : Int) = (2192586276288997571386640625 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.lo) = N3.frac (2192586276288997571386640625) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10804749089132892227532166808305359 : Int) * 8643244688937568774821773312 + (2192586276288997571386640625 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-7998238655482975336157266808305359 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.lo)) = N3.frac (-7998238655482975336157266808305359) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316187488919 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882835766633 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882835766633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5738551009246623260839 : Int) * (-1882835766633 : Int) * (11063353201840088031771869839360000 : Int) = (-10804749088857441779088328891785087 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10804749088857441779088328891785087) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1555683950003 : Int) * (8643244688937568774821773312 : Int) = (2192586276291816378222421875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.hi) = N3.frac (2192586276291816378222421875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10804749088857441779088328891785087 : Int) * 8643244688937568774821773312 + (2192586276291816378222421875 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-7998238655203916814963628891785087 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.hi)) = N3.frac (-7998238655203916814963628891785087) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-794890684858 : Int) * 11063353201840088031771869839360000 ≤ (-7998238655482975336157266808305359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5602802060213662697143414256828416 rfl
  have hInt80 : (-7998238655482975336157266808305359 : Int) * 1099511627776 < ((-794890684858 : Int)+1) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5460551141626425334628455582531583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.lo))) = N3.frac (-794890684858) 1099511627776 := root129_rdn_cert (-794890684858 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-794890684829 : Int)-1) * 11063353201840088031771869839360000 < (-7998238655203916814963628891785087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2657001291071417895888527177023487 rfl
  have hInt84 : (-7998238655203916814963628891785087 : Int) * 1099511627776 ≤ (-794890684829 : Int) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8406351910768670135883342662336512 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.hi))) = N3.frac (-794890684829) 1099511627776 := root129_rup_cert (-794890684829 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P08.g.lo = N3.frac (-397445342429) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-794890684858 : Int) * 549755813888 = (-397445342429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.lo))) = q11EdgeS002G022082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P08.g.hi = N3.frac (-794890684829) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-794890684829 : Int) * 1099511627776 = (-794890684829 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P08AtanValue.hi))) = q11EdgeS002G022082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P08.l.lo = N3.frac (316187488871) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316187488871 : Int) * 2199023255552 = (316187488871 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.lo) = q11EdgeS002G022082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P08.l.hi = N3.frac (316187488919) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316187488919 : Int) * 2199023255552 = (316187488919 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P08LogValue.hi) = q11EdgeS002G022082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P08.a.lo = N3.frac (1555683950001) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1555683950001 : Int) * 1099511627776 = (1555683950001 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082P08AtanValue.lo = q11EdgeS002G022082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P08.a.hi = N3.frac (1555683950003) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1555683950003 : Int) * 1099511627776 = (1555683950003 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082P08AtanValue.hi = q11EdgeS002G022082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P08_exact : edge (q11EdgeS002G022082X - pinnedEdge 8) q11EdgeS002G022082Y = q11EdgeS002G022082P08 := by
  rw [q11EdgeS002G022082P08U_exact]
  exact q11EdgeS002G022082P08AtU_exact

end Li2Lean.P0.Q11Data
end
