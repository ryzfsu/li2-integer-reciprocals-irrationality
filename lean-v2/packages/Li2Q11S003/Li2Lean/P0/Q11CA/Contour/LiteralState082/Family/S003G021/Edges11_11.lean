/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082F02U : Rat := ((24763948247504555734421 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082F02LogArgument : Rat := ((615841352663664774134334517509111114684205241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082F02AtanArgument : Rat := ((24763948247504555734421 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082F02U_exact : q11EdgeS003G021082X + frequencyEdge 2 = q11EdgeS003G021082F02U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 2 + (5 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (24763948247504555734421 : Int) * 5098709782749406645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G021082X + frequencyEdge 2) = N3.frac (24763948247504555734421) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082F02U = N3.frac (24763948247504555734421) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24763948247504555734421 : Int) * 5098709782749406645000 = (24763948247504555734421 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X + frequencyEdge 2) = q11EdgeS003G021082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082F02LogArgument_exact : q11EdgeS003G021082F02U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082F02LogArgument := by
  have hBridge1 : q11EdgeS003G021082F02U = N3.frac (24763948247504555734421) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24763948247504555734421 : Int) * (24763948247504555734421 : Int) * (25996841448704501507676213099570156025000000 : Int) = (613253132805083957199112017509111114684205241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082F02U * q11EdgeS003G021082F02U) = N3.frac (613253132805083957199112017509111114684205241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02U ^ 2) = (q11EdgeS003G021082F02U * q11EdgeS003G021082F02U) := pow_two q11EdgeS003G021082F02U
  have hBridge8 : (q11EdgeS003G021082F02U ^ 2) = N3.frac (613253132805083957199112017509111114684205241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((613253132805083957199112017509111114684205241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (615841352663664774134334517509111114684205241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082F02U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (615841352663664774134334517509111114684205241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082F02LogArgument = N3.frac (615841352663664774134334517509111114684205241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615841352663664774134334517509111114684205241 : Int) * 25996841448704501507676213099570156025000000 = (615841352663664774134334517509111114684205241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082F02U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082F02AtanArgument_exact : q11EdgeS003G021082F02U / q11EdgeS003G021082Y = q11EdgeS003G021082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G021082F02U = N3.frac (24763948247504555734421) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24763948247504555734421 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (24763948247504555734421 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082F02U / q11EdgeS003G021082Y) = N3.frac (24763948247504555734421) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082F02AtanArgument = N3.frac (24763948247504555734421) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24763948247504555734421 : Int) * 1608794535850000000000 = (24763948247504555734421 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082F02U / q11EdgeS003G021082Y) = q11EdgeS003G021082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082F02LogK : Int := 5
def q11EdgeS003G021082F02LogDown : Rat := ((406975358823 : Rat) / 549755813888)
def q11EdgeS003G021082F02LogUp : Rat := ((813950717647 : Rat) / 1099511627776)
def q11EdgeS003G021082F02LogY : Rat := ((-142780455065 : Rat) / 956731172711)
theorem q11EdgeS003G021082F02LogK_exact : logRed q11EdgeS003G021082F02LogArgument = q11EdgeS003G021082F02LogK := by
  have hBridge1 : q11EdgeS003G021082F02LogArgument = N3.frac (615841352663664774134334517509111114684205241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12103913344566130730085637825368361442788361 : Int) * 615841352663664774134334517509111114684205241 + (-286730616153865407334633261955140191053641290 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082F02LogArgument.num = (615841352663664774134334517509111114684205241 : Int) ∧ q11EdgeS003G021082F02LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (12103913344566130730085637825368361442788361) (-286730616153865407334633261955140191053641290) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 615841352663664774134334517509111114684205241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (615841352663664774134334517509111114684205241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 615841352663664774134334517509111114684205241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (415949463179272024122819409593122496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615841352663664774134334517509111114684205241 : Int) * 1 * (415949463179272024122819409593122496400000000 : Int) = (615841352663664774134334517509111114684205241 : Int) * 25996841448704501507676213099570156025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082F02LogArgument / pow2z (4 : Int)) = N3.frac (615841352663664774134334517509111114684205241) (415949463179272024122819409593122496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (415949463179272024122819409593122496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415949463179272024122819409593122496399999999 rfl
  have hInt41 : (4 : Int) * 415949463179272024122819409593122496400000000 < (615841352663664774134334517509111114684205241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183726205273906225911725914154843358452615722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G021082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G021082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 615841352663664774134334517509111114684205241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G021082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G021082F02LogDown_exact : rdn (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK) = q11EdgeS003G021082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogArgument = N3.frac (615841352663664774134334517509111114684205241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (831898926358544048245638819186244992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615841352663664774134334517509111114684205241 : Int) * 1 * (831898926358544048245638819186244992800000000 : Int) = (615841352663664774134334517509111114684205241 : Int) * 25996841448704501507676213099570156025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK) = N3.frac (615841352663664774134334517509111114684205241) (831898926358544048245638819186244992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (831898926358544048245638819186244992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813950717646 : Int) * 831898926358544048245638819186244992800000000 ≤ (615841352663664774134334517509111114684205241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525895684793762470586188995750217779980374016 rfl
  have hInt18 : (615841352663664774134334517509111114684205241 : Int) * 1099511627776 < ((813950717646 : Int)+1) * 831898926358544048245638819186244992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306003241564781577659449823436027212819625983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK)) = N3.frac (813950717646) 1099511627776 := root129_rdn_cert (813950717646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F02LogDown = N3.frac (406975358823) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813950717646 : Int) * 549755813888 = (406975358823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK)) = q11EdgeS003G021082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F02LogUp_exact : rup (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK) = q11EdgeS003G021082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogArgument = N3.frac (615841352663664774134334517509111114684205241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (831898926358544048245638819186244992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615841352663664774134334517509111114684205241 : Int) * 1 * (831898926358544048245638819186244992800000000 : Int) = (615841352663664774134334517509111114684205241 : Int) * 25996841448704501507676213099570156025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK) = N3.frac (615841352663664774134334517509111114684205241) (831898926358544048245638819186244992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (831898926358544048245638819186244992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813950717647 : Int)-1) * 831898926358544048245638819186244992800000000 < (615841352663664774134334517509111114684205241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525895684793762470586188995750217779980374015 rfl
  have hInt18 : (615841352663664774134334517509111114684205241 : Int) * 1099511627776 ≤ (813950717647 : Int) * 831898926358544048245638819186244992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306003241564781577659449823436027212819625984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK)) = N3.frac (813950717647) 1099511627776 := root129_rup_cert (813950717647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F02LogUp = N3.frac (813950717647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813950717647 : Int) * 1099511627776 = (813950717647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082F02LogArgument / pow2z q11EdgeS003G021082F02LogK)) = q11EdgeS003G021082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F02LogY_exact : logCoordinate q11EdgeS003G021082F02LogDown = q11EdgeS003G021082F02LogY := by
  have hBridge1 : q11EdgeS003G021082F02LogDown = N3.frac (406975358823) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((406975358823 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142780455065 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082F02LogDown - (1 : Rat)) = N3.frac (-142780455065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((406975358823 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (956731172711 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082F02LogDown + (1 : Rat)) = N3.frac (956731172711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142780455065 : Int) * 549755813888 * (956731172711 : Int) = (-142780455065 : Int) * 549755813888 * (956731172711 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082F02LogDown - (1 : Rat)) / (q11EdgeS003G021082F02LogDown + (1 : Rat))) = N3.frac (-142780455065) (956731172711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082F02LogDown = ((q11EdgeS003G021082F02LogDown - (1 : Rat)) / (q11EdgeS003G021082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082F02LogDown = N3.frac (-142780455065) (956731172711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt23 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142780455065 : Int) * 956731172711 = (-142780455065 : Int) * 956731172711 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082F02LogDown = q11EdgeS003G021082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082F02LogH0 : Rat := ((448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468 : Rat) / 445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493)
def q11EdgeS003G021082F02LogH1 : Rat := ((164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671 : Rat) / 486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333)
def q11EdgeS003G021082F02LogH2 : Rat := ((540066600855220831526475620233135873199448662680621960974825650809531217248 : Rat) / 2657313455136458805059184731346809166214066096584139856655290757176861291865)
def q11EdgeS003G021082F02LogH3 : Rat := ((84408915857119352335780136499098301440982195993359 : Rat) / 580621258828293471591926265423451630304512674542613)
def q11EdgeS003G021082F02LogH4 : Rat := ((10252156230343734779372756 : Rat) / 90618119146859565797862579)
def q11EdgeS003G021082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F02LogP1 : Rat := ((20386258348568484154225 : Rat) / 915334536836965311089521)
def q11EdgeS003G021082F02LogP2 : Rat := ((415599529454578218773873425674204913585350625 : Rat) / 837837314326541806048955649961690664220076009441)
def q11EdgeS003G021082F02LogP3 : Rat := ((8472519377004528846296141322699889898763576570112174762403200140625 : Rat) / 766901430053812064952145665612354737724117199591382354013070925592167761)
def q11EdgeS003G021082F02LogP4 : Rat := ((172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625 : Rat) / 701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481)
def q11EdgeS003G021082F02LogP5 : Rat := ((3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625 : Rat) / 642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601)
def q11EdgeS003G021082F02LogP6 : Rat := ((71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625 : Rat) / 588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121)
theorem q11EdgeS003G021082F02LogH6_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 6 0 = q11EdgeS003G021082F02LogH6 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082F02LogH5_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 5 1 = q11EdgeS003G021082F02LogH5 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20386258348568484154225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 915334536836965311089521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH6)) = q11EdgeS003G021082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 5 0 q11EdgeS003G021082F02LogH6 q11EdgeS003G021082F02LogH5 q11EdgeS003G021082F02LogH6_exact hBridge32
theorem q11EdgeS003G021082F02LogH4_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 4 2 = q11EdgeS003G021082F02LogH4 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH4 = N3.frac (10252156230343734779372756) (90618119146859565797862579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10068679905206618421984731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20386258348568484154225 : Int) * (1 : Int) * (10068679905206618421984731 : Int) = (20386258348568484154225 : Int) * 915334536836965311089521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH5) = N3.frac (20386258348568484154225) (10068679905206618421984731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10068679905206618421984731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90618119146859565797862579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10068679905206618421984731 + (20386258348568484154225 : Int) * 9) * (90618119146859565797862579 : Int) = (10252156230343734779372756 : Int) * 9 * 10068679905206618421984731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH5)) = N3.frac (10252156230343734779372756) (90618119146859565797862579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90618119146859565797862579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90618119146859565797862579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10252156230343734779372756 : Int) * 90618119146859565797862579 = (10252156230343734779372756 : Int) * 90618119146859565797862579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH5)) = q11EdgeS003G021082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 4 1 q11EdgeS003G021082F02LogH5 q11EdgeS003G021082F02LogH4 q11EdgeS003G021082F02LogH5_exact hBridge32
theorem q11EdgeS003G021082F02LogH3_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 3 3 = q11EdgeS003G021082F02LogH3 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH3 = N3.frac (84408915857119352335780136499098301440982195993359) (580621258828293471591926265423451630304512674542613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F02LogH4 = N3.frac (10252156230343734779372756) (90618119146859565797862579) := rfl
  have hInt19 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90618119146859565797862579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82945894118327638798846609346207375757787524934659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20386258348568484154225 : Int) * (10252156230343734779372756 : Int) * (82945894118327638798846609346207375757787524934659 : Int) = (209003105541673362419075307555846526170667294100 : Int) * 915334536836965311089521 * 90618119146859565797862579 := rfl
  have hBridge23 : ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH4) = N3.frac (209003105541673362419075307555846526170667294100) (82945894118327638798846609346207375757787524934659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82945894118327638798846609346207375757787524934659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (580621258828293471591926265423451630304512674542613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82945894118327638798846609346207375757787524934659 + (209003105541673362419075307555846526170667294100 : Int) * 7) * (580621258828293471591926265423451630304512674542613 : Int) = (84408915857119352335780136499098301440982195993359 : Int) * 7 * 82945894118327638798846609346207375757787524934659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH4)) = N3.frac (84408915857119352335780136499098301440982195993359) (580621258828293471591926265423451630304512674542613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (580621258828293471591926265423451630304512674542613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (580621258828293471591926265423451630304512674542613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84408915857119352335780136499098301440982195993359 : Int) * 580621258828293471591926265423451630304512674542613 = (84408915857119352335780136499098301440982195993359 : Int) * 580621258828293471591926265423451630304512674542613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH4)) = q11EdgeS003G021082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 3 2 q11EdgeS003G021082F02LogH4 q11EdgeS003G021082F02LogH3 q11EdgeS003G021082F02LogH4_exact hBridge32
theorem q11EdgeS003G021082F02LogH2_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 2 4 = q11EdgeS003G021082F02LogH2 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH2 = N3.frac (540066600855220831526475620233135873199448662680621960974825650809531217248) (2657313455136458805059184731346809166214066096584139856655290757176861291865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F02LogH3 = N3.frac (84408915857119352335780136499098301440982195993359) (580621258828293471591926265423451630304512674542613) := rfl
  have hInt19 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (580621258828293471591926265423451630304512674542613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531462691027291761011836946269361833242813219316827971331058151435372258373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20386258348568484154225 : Int) * (84408915857119352335780136499098301440982195993359 : Int) * (531462691027291761011836946269361833242813219316827971331058151435372258373 : Int) = (1720781965585814102927734792754807991327088672758797928753499874831791775 : Int) * 915334536836965311089521 * 580621258828293471591926265423451630304512674542613 := rfl
  have hBridge23 : ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH3) = N3.frac (1720781965585814102927734792754807991327088672758797928753499874831791775) (531462691027291761011836946269361833242813219316827971331058151435372258373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (531462691027291761011836946269361833242813219316827971331058151435372258373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2657313455136458805059184731346809166214066096584139856655290757176861291865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 531462691027291761011836946269361833242813219316827971331058151435372258373 + (1720781965585814102927734792754807991327088672758797928753499874831791775 : Int) * 5) * (2657313455136458805059184731346809166214066096584139856655290757176861291865 : Int) = (540066600855220831526475620233135873199448662680621960974825650809531217248 : Int) * 5 * 531462691027291761011836946269361833242813219316827971331058151435372258373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH3)) = N3.frac (540066600855220831526475620233135873199448662680621960974825650809531217248) (2657313455136458805059184731346809166214066096584139856655290757176861291865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2657313455136458805059184731346809166214066096584139856655290757176861291865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2657313455136458805059184731346809166214066096584139856655290757176861291865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (540066600855220831526475620233135873199448662680621960974825650809531217248 : Int) * 2657313455136458805059184731346809166214066096584139856655290757176861291865 = (540066600855220831526475620233135873199448662680621960974825650809531217248 : Int) * 2657313455136458805059184731346809166214066096584139856655290757176861291865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH3)) = q11EdgeS003G021082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 2 3 q11EdgeS003G021082F02LogH3 q11EdgeS003G021082F02LogH2 q11EdgeS003G021082F02LogH3_exact hBridge32
theorem q11EdgeS003G021082F02LogH1_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 1 5 = q11EdgeS003G021082F02LogH1 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH1 = N3.frac (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671) (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F02LogH2 = N3.frac (540066600855220831526475620233135873199448662680621960974825650809531217248) (2657313455136458805059184731346809166214066096584139856655290757176861291865) := rfl
  have hInt19 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2657313455136458805059184731346809166214066096584139856655290757176861291865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20386258348568484154225 : Int) * (540066600855220831526475620233135873199448662680621960974825650809531217248 : Int) * (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) = (2201987450093549784180493214416434721978769262553112185499094067688414690441186625381992802414560 : Int) * 915334536836965311089521 * 2657313455136458805059184731346809166214066096584139856655290757176861291865 := rfl
  have hBridge23 : ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH2) = N3.frac (2201987450093549784180493214416434721978769262553112185499094067688414690441186625381992802414560) (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 + (2201987450093549784180493214416434721978769262553112185499094067688414690441186625381992802414560 : Int) * 3) * (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) = (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671 : Int) * 3 * 486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH2)) = N3.frac (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671) (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671 : Int) * 486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 = (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671 : Int) * 486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH2)) = q11EdgeS003G021082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 1 4 q11EdgeS003G021082F02LogH2 q11EdgeS003G021082F02LogH1 q11EdgeS003G021082F02LogH2_exact hBridge32
theorem q11EdgeS003G021082F02LogH0_exact : hsum (q11EdgeS003G021082F02LogY ^ 2) 0 6 = q11EdgeS003G021082F02LogH0 := by
  have hBridge1 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt2 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge6 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge8 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F02LogH0 = N3.frac (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468) (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F02LogH1 = N3.frac (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671) (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333) := rfl
  have hInt19 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20386258348568484154225 : Int) * (164357372829291317761021790390278839655507831008091716660260903467079790224388241736240745784017671 : Int) * (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) = (3350631863989923067713053813437238366156662862891558773988393771840614278019340810964781690448637716301278028220889309975 : Int) * 915334536836965311089521 * 486466156137593303930523891527587214800587185236615813424285428198174126601841165332576258944809333 := rfl
  have hBridge23 : ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH1) = N3.frac (3350631863989923067713053813437238366156662862891558773988393771840614278019340810964781690448637716301278028220889309975) (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 + (3350631863989923067713053813437238366156662862891558773988393771840614278019340810964781690448637716301278028220889309975 : Int) * 1) * (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) = (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468 : Int) * 1 * 445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH1)) = N3.frac (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468) (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468 : Int) * 445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 = (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468 : Int) * 445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F02LogY ^ 2) * q11EdgeS003G021082F02LogH1)) = q11EdgeS003G021082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 0 5 q11EdgeS003G021082F02LogH1 q11EdgeS003G021082F02LogH0 q11EdgeS003G021082F02LogH1_exact hBridge32
theorem q11EdgeS003G021082F02LogP0_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F02LogP0 := by
  have hBridge1 : q11EdgeS003G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082F02LogP1_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F02LogP1 := by
  have hBridge1 : q11EdgeS003G021082F02LogP1 = N3.frac (20386258348568484154225) (915334536836965311089521) := rfl
  have hBridge2 : q11EdgeS003G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt4 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge8 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge10 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20386258348568484154225 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 1 * 915334536836965311089521 := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogP0 * (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20386258348568484154225 : Int) * 915334536836965311089521 = (20386258348568484154225 : Int) * 915334536836965311089521 := rfl
  have hBridge19 : (q11EdgeS003G021082F02LogP0 * (q11EdgeS003G021082F02LogY ^ 2)) = q11EdgeS003G021082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 0 q11EdgeS003G021082F02LogP0 q11EdgeS003G021082F02LogP1 q11EdgeS003G021082F02LogP0_exact hBridge19
theorem q11EdgeS003G021082F02LogP2_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F02LogP2 := by
  have hBridge1 : q11EdgeS003G021082F02LogP2 = N3.frac (415599529454578218773873425674204913585350625) (837837314326541806048955649961690664220076009441) := rfl
  have hBridge2 : q11EdgeS003G021082F02LogP1 = N3.frac (20386258348568484154225) (915334536836965311089521) := rfl
  have hBridge3 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt4 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge8 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge10 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge9.trans hBridge8
  have hInt11 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837837314326541806048955649961690664220076009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20386258348568484154225 : Int) * (20386258348568484154225 : Int) * (837837314326541806048955649961690664220076009441 : Int) = (415599529454578218773873425674204913585350625 : Int) * 915334536836965311089521 * 915334536836965311089521 := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogP1 * (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (415599529454578218773873425674204913585350625) (837837314326541806048955649961690664220076009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837837314326541806048955649961690664220076009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837837314326541806048955649961690664220076009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (415599529454578218773873425674204913585350625 : Int) * 837837314326541806048955649961690664220076009441 = (415599529454578218773873425674204913585350625 : Int) * 837837314326541806048955649961690664220076009441 := rfl
  have hBridge19 : (q11EdgeS003G021082F02LogP1 * (q11EdgeS003G021082F02LogY ^ 2)) = q11EdgeS003G021082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 1 q11EdgeS003G021082F02LogP1 q11EdgeS003G021082F02LogP2 q11EdgeS003G021082F02LogP1_exact hBridge19
theorem q11EdgeS003G021082F02LogP3_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F02LogP3 := by
  have hBridge1 : q11EdgeS003G021082F02LogP3 = N3.frac (8472519377004528846296141322699889898763576570112174762403200140625) (766901430053812064952145665612354737724117199591382354013070925592167761) := rfl
  have hBridge2 : q11EdgeS003G021082F02LogP2 = N3.frac (415599529454578218773873425674204913585350625) (837837314326541806048955649961690664220076009441) := rfl
  have hBridge3 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt4 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge8 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge10 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge9.trans hBridge8
  have hInt11 : (837837314326541806048955649961690664220076009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (766901430053812064952145665612354737724117199591382354013070925592167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415599529454578218773873425674204913585350625 : Int) * (20386258348568484154225 : Int) * (766901430053812064952145665612354737724117199591382354013070925592167761 : Int) = (8472519377004528846296141322699889898763576570112174762403200140625 : Int) * 837837314326541806048955649961690664220076009441 * 915334536836965311089521 := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogP2 * (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (8472519377004528846296141322699889898763576570112174762403200140625) (766901430053812064952145665612354737724117199591382354013070925592167761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766901430053812064952145665612354737724117199591382354013070925592167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (766901430053812064952145665612354737724117199591382354013070925592167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8472519377004528846296141322699889898763576570112174762403200140625 : Int) * 766901430053812064952145665612354737724117199591382354013070925592167761 = (8472519377004528846296141322699889898763576570112174762403200140625 : Int) * 766901430053812064952145665612354737724117199591382354013070925592167761 := rfl
  have hBridge19 : (q11EdgeS003G021082F02LogP2 * (q11EdgeS003G021082F02LogY ^ 2)) = q11EdgeS003G021082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 2 q11EdgeS003G021082F02LogP2 q11EdgeS003G021082F02LogP3 q11EdgeS003G021082F02LogP2_exact hBridge19
theorem q11EdgeS003G021082F02LogP4_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F02LogP4 := by
  have hBridge1 : q11EdgeS003G021082F02LogP4 = N3.frac (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625) (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481) := rfl
  have hBridge2 : q11EdgeS003G021082F02LogP3 = N3.frac (8472519377004528846296141322699889898763576570112174762403200140625) (766901430053812064952145665612354737724117199591382354013070925592167761) := rfl
  have hBridge3 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt4 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge8 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge10 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge9.trans hBridge8
  have hInt11 : (766901430053812064952145665612354737724117199591382354013070925592167761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8472519377004528846296141322699889898763576570112174762403200140625 : Int) * (20386258348568484154225 : Int) * (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 : Int) = (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625 : Int) * 766901430053812064952145665612354737724117199591382354013070925592167761 * 915334536836965311089521 := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogP3 * (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625) (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625 : Int) * 701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 = (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625 : Int) * 701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 := rfl
  have hBridge19 : (q11EdgeS003G021082F02LogP3 * (q11EdgeS003G021082F02LogY ^ 2)) = q11EdgeS003G021082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 3 q11EdgeS003G021082F02LogP3 q11EdgeS003G021082F02LogP4 q11EdgeS003G021082F02LogP3_exact hBridge19
theorem q11EdgeS003G021082F02LogP5_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F02LogP5 := by
  have hBridge1 : q11EdgeS003G021082F02LogP5 = N3.frac (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625) (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601) := rfl
  have hBridge2 : q11EdgeS003G021082F02LogP4 = N3.frac (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625) (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481) := rfl
  have hBridge3 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt4 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge8 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge10 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge9.trans hBridge8
  have hInt11 : (701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172722968882866828438802863415259669271065957433385762746173401491911353747876604187890625 : Int) * (20386258348568484154225 : Int) * (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 : Int) = (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625 : Int) * 701971365277912415484161459635767986725234033530470149241393114283079547766004567579475121132481 * 915334536836965311089521 := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogP4 * (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625) (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625 : Int) * 642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 = (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625 : Int) * 642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 := rfl
  have hBridge19 : (q11EdgeS003G021082F02LogP4 * (q11EdgeS003G021082F02LogY ^ 2)) = q11EdgeS003G021082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 4 q11EdgeS003G021082F02LogP4 q11EdgeS003G021082F02LogP5 q11EdgeS003G021082F02LogP4_exact hBridge19
theorem q11EdgeS003G021082F02LogP6_exact : (q11EdgeS003G021082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F02LogP6 := by
  have hBridge1 : q11EdgeS003G021082F02LogP6 = N3.frac (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625) (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121) := rfl
  have hBridge2 : q11EdgeS003G021082F02LogP5 = N3.frac (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625) (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601) := rfl
  have hBridge3 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hInt4 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge8 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge10 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge9.trans hBridge8
  have hInt11 : (642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3521175066377878386313436223483982246245119537629288312764233068332948389320951088513313429638605594939931640625 : Int) * (20386258348568484154225 : Int) * (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 : Int) = (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625 : Int) * 642538634509470153991597889852294828117618371334404296278965370607617810704920596156688435452479697533507824685491831601 * 915334536836965311089521 := rfl
  have hBridge15 : (q11EdgeS003G021082F02LogP5 * (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625) (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625 : Int) * 588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 = (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625 : Int) * 588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 := rfl
  have hBridge19 : (q11EdgeS003G021082F02LogP5 * (q11EdgeS003G021082F02LogY ^ 2)) = q11EdgeS003G021082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02LogY ^ 2) 5 q11EdgeS003G021082F02LogP5 q11EdgeS003G021082F02LogP6 q11EdgeS003G021082F02LogP5_exact hBridge19
def q11EdgeS003G021082F02LogPositive : QI := ⟨((3479970066765 : Rat) / 1099511627776), ((3479970066849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082F02LogPositive_exact : logPos q11EdgeS003G021082F02LogArgument q11EdgeS003G021082F02LogK = q11EdgeS003G021082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082F02LogArgument q11EdgeS003G021082F02LogK q11EdgeS003G021082F02LogDown q11EdgeS003G021082F02LogUp q11EdgeS003G021082F02LogY q11EdgeS003G021082F02LogH0 q11EdgeS003G021082F02LogP6 q11EdgeS003G021082F02LogPositive
    q11EdgeS003G021082F02LogDown_exact q11EdgeS003G021082F02LogUp_exact q11EdgeS003G021082F02LogY_exact q11EdgeS003G021082F02LogH0_exact q11EdgeS003G021082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02LogDown = N3.frac (406975358823) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G021082F02LogUp = N3.frac (813950717647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082F02LogY = N3.frac (-142780455065) (956731172711) := rfl
  have hBridge7 : q11EdgeS003G021082F02LogH0 = N3.frac (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468) (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493) := rfl
  have hBridge8 : q11EdgeS003G021082F02LogP6 = N3.frac (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625) (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (406975358823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406975358822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (956731172711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956731172710 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142780455065 : Int) * 1 < (0 : Int) * 956731172711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142780455064 rfl
  have hBridge16 : q11EdgeS003G021082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082F02LogY) = N3.frac (142780455065) (956731172711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142780455065) (956731172711))
  have hInt18 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142780455065 : Int) * (448629905579052739783890391481077554251666194197633736095311395602919757096529313947549867459017068107022200535266728609468 : Int) * (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) = (-64055582074345132517978899851749252532610124742014807385884677277065122960921718577543421617578892221922727914483070092013695707555420 : Int) * 956731172711 * 445279273715062816716177337667640315885509531334742177321323001831079142818509973136585085768568430390720922507045839299493 := rfl
  have hBridge22 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0) = N3.frac (-64055582074345132517978899851749252532610124742014807385884677277065122960921718577543421617578892221922727914483070092013695707555420) (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64055582074345132517978899851749252532610124742014807385884677277065122960921718577543421617578892221922727914483070092013695707555420 : Int) * (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) = (-128111164148690265035957799703498505065220249484029614771769354554130245921843437155086843235157784443845455828966140184027391415110840 : Int) * 1 * 426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) = N3.frac (-128111164148690265035957799703498505065220249484029614771769354554130245921843437155086843235157784443845455828966140184027391415110840) (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562689770380331540835405364771959305612248863741605638030907905790514286745139751445845957664310664269400466024164610339152443189769132964480364657260281031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142780455065 : Int) * (71783584593717209604999044584259228319059129558344551457771890373190675852929425975307919715736618030624124716288522165900019775390625 : Int) * (562689770380331540835405364771959305612248863741605638030907905790514286745139751445845957664310664269400466024164610339152443189769132964480364657260281031 : Int) = (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * 956731172711 * 588137803418581999129002523387247291952891484927073947422043785120279488002948685647873342386164791788384730358323756022014774133560507167753121 := rfl
  have hBridge32 : ((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) = N3.frac (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625) (562689770380331540835405364771959305612248863741605638030907905790514286745139751445845957664310664269400466024164610339152443189769132964480364657260281031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (956731172711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142780455065 : Int) * (-142780455065 : Int) * (915334536836965311089521 : Int) = (20386258348568484154225 : Int) * 956731172711 * 956731172711 := rfl
  have hBridge37 : (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) = N3.frac (20386258348568484154225) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082F02LogY ^ 2) = (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogY) := pow_two q11EdgeS003G021082F02LogY
  have hBridge39 : (q11EdgeS003G021082F02LogY ^ 2) = N3.frac (20386258348568484154225) (915334536836965311089521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 915334536836965311089521 - (20386258348568484154225 : Int) * 1) * (915334536836965311089521 : Int) = (894948278488396826935296 : Int) * 1 * 915334536836965311089521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2)) = N3.frac (894948278488396826935296) (915334536836965311089521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (562689770380331540835405364771959305612248863741605638030907905790514286745139751445845957664310664269400466024164610339152443189769132964480364657260281031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (915334536836965311089521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (550157588355702771009664531717302376626318800612803178867782219845526904364948767824668650944470500201129043441977209461644578003703636471727931954934317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (894948278488396826935296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * 915334536836965311089521 * (550157588355702771009664531717302376626318800612803178867782219845526904364948767824668650944470500201129043441977209461644578003703636471727931954934317056 : Int) = (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * 562689770380331540835405364771959305612248863741605638030907905790514286745139751445845957664310664269400466024164610339152443189769132964480364657260281031 * (894948278488396826935296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))) = N3.frac (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625) (550157588355702771009664531717302376626318800612803178867782219845526904364948767824668650944470500201129043441977209461644578003703636471727931954934317056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (550157588355702771009664531717302376626318800612803178867782219845526904364948767824668650944470500201129043441977209461644578003703636471727931954934317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * (275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 : Int) = (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * 1 * 550157588355702771009664531717302376626318800612803178867782219845526904364948767824668650944470500201129043441977209461644578003703636471727931954934317056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2)))) = N3.frac (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625) (275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G021082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G021082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((813950717647 : Int) * 549755813888 - (406975358823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G021082F02LogUp - q11EdgeS003G021082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813950717646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (406975358823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (813950717646 : Int) = (1 : Int) * 1099511627776 * (406975358823 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082F02LogUp - q11EdgeS003G021082F02LogDown) / q11EdgeS003G021082F02LogDown) = N3.frac (1) (813950717646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128111164148690265035957799703498505065220249484029614771769354554130245921843437155086843235157784443845455828966140184027391415110840 : Int) * 275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 - (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * 426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523) * (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) = (-1737164633700307494523354553625145363630226749636657961384083942837467680306725789760731254671390524388153949808070055028245716407932889087299219631986869165 : Int) * 426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 * 275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) = N3.frac (-1737164633700307494523354553625145363630226749636657961384083942837467680306725789760731254671390524388153949808070055028245716407932889087299219631986869165) (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1737164633700307494523354553625145363630226749636657961384083942837467680306725789760731254671390524388153949808070055028245716407932889087299219631986869165 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088) * (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 : Int) = (1743621337986130440126352775414584523042792554328456891682055125586054766666734334747635131875745236190560486040140419917965304126035406772355965605644579885609130578161123 : Int) * 5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogK : Rat) * L2.lo)) = N3.frac (1743621337986130440126352775414584523042792554328456891682055125586054766666734334747635131875745236190560486040140419917965304126035406772355965605644579885609130578161123) (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128111164148690265035957799703498505065220249484029614771769354554130245921843437155086843235157784443845455828966140184027391415110840 : Int) * 275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 + (10249292874487866327323752484630756355320997530983227525203979638449457374296170454083696230511359764096596632958989212683544248822772525634765625 : Int) * 426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523) * (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) = (-1737164633269837193794864167877547759275734982713176065082788386778900535491848580040292095599875282706676839716012996443968169475224030636742773555326712915 : Int) * 426012561725314406301899198311803352973286016325655884405462864207867148635405700436614156085194991151367000122889719993237188637735523 * 275078794177851385504832265858651188313159400306401589433891109922763452182474383912334325472235250100564521720988604730822289001851818235863965977467158528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) = N3.frac (-1737164633269837193794864167877547759275734982713176065082788386778900535491848580040292095599875282706676839716012996443968169475224030636742773555326712915) (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813950717646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1737164633269837193794864167877547759275734982713176065082788386778900535491848580040292095599875282706676839716012996443968169475224030636742773555326712915 : Int) * 813950717646 + (1 : Int) * 5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088) * (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) = (-1737164633262740136746445620637269210487612553382544665124396865385362908706819621594515267435735721120809002133358429069533495716637650742943765117867490387 : Int) * 5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 * 813950717646 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogUp - q11EdgeS003G021082F02LogDown) / q11EdgeS003G021082F02LogDown)) = N3.frac (-1737164633262740136746445620637269210487612553382544665124396865385362908706819621594515267435735721120809002133358429069533495716637650742943765117867490387) (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1737164633262740136746445620637269210487612553382544665124396865385362908706819621594515267435735721120809002133358429069533495716637650742943765117867490387 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088) * (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 : Int) = (1743621338027860115210065563650873599716359523643916302447947995009375244962104888213297720921728990689818532366710580518558059965573889613951786496005776374253321979417117 : Int) * 5776654677734879095601477583031674954576347406434433378111713308378032495831962062159020834916940252111854956140760699347268069038888182953143285526810329088 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogUp - q11EdgeS003G021082F02LogDown) / q11EdgeS003G021082F02LogDown)) + ((q11EdgeS003G021082F02LogK : Rat) * L2.hi)) = N3.frac (1743621338027860115210065563650873599716359523643916302447947995009375244962104888213297720921728990689818532366710580518558059965573889613951786496005776374253321979417117) (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3479970066765 : Int) * 550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 ≤ (1743621337986130440126352775414584523042792554328456891682055125586054766666734334747635131875745236190560486040140419917965304126035406772355965605644579885609130578161123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31946075121024276966456634982881141033399967711940314019939042099684467819982556441860697453163242436573254605758745224309610137345827132795470356131039282072346530152448 rfl
  have hInt115 : (1743621337986130440126352775414584523042792554328456891682055125586054766666734334747635131875745236190560486040140419917965304126035406772355965605644579885609130578161123 : Int) * 1099511627776 < ((3479970066765 : Int)+1) * 550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518958644969353444400566602534635467641254745578697024438285569981655606321706940758058129118963170156491526215160358335877545494567184699741540363817760717927653469847551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogK : Rat) * L2.lo))) = N3.frac (3479970066765) 1099511627776 := root129_rdn_cert (3479970066765 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3479970066849 : Int)-1) * 550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 < (1743621338027860115210065563650873599716359523643916302447947995009375244962104888213297720921728990689818532366710580518558059965573889613951786496005776374253321979417117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189117285476310262853314728070692445224879937053728943653813744806213280188465693184742916697849298004971007496955913333462422445032833672208360416531026164352680347041791 rfl
  have hInt119 : (1743621338027860115210065563650873599716359523643916302447947995009375244962104888213297720921728990689818532366710580518558059965573889613951786496005776374253321979417117 : Int) * 1099511627776 ≤ (3479970066849 : Int) * 550904720090377721367023237517516608674654713290637338458224612081340074141689497199918826572126412593064780820919103560187155631913011832537010719948800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361787434614067458513708509446824163449774776236908394804410867275126793953223804015175909874277114588093773323963190226724733186880178160328650303417773835647319652958208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogUp - q11EdgeS003G021082F02LogDown) / q11EdgeS003G021082F02LogDown)) + ((q11EdgeS003G021082F02LogK : Rat) * L2.hi))) = N3.frac (3479970066849) 1099511627776 := root129_rup_cert (3479970066849 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082F02LogPositive.lo = N3.frac (3479970066765) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G021082F02LogPositive.hi = N3.frac (3479970066849) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3479970066765 : Int) * 1099511627776 = (3479970066765 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogK : Rat) * L2.lo))) = q11EdgeS003G021082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3479970066849 : Int) * 1099511627776 = (3479970066849 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082F02LogY * q11EdgeS003G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F02LogY) * q11EdgeS003G021082F02LogP6) / ((1 : Rat) - (q11EdgeS003G021082F02LogY ^ 2))))) + ((q11EdgeS003G021082F02LogUp - q11EdgeS003G021082F02LogDown) / q11EdgeS003G021082F02LogDown)) + ((q11EdgeS003G021082F02LogK : Rat) * L2.hi))) = q11EdgeS003G021082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082F02LogValue : QI := ⟨((3479970066765 : Rat) / 1099511627776), ((3479970066849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082F02LogValue_exact : logI q11EdgeS003G021082F02LogArgument = q11EdgeS003G021082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082F02LogArgument q11EdgeS003G021082F02LogK q11EdgeS003G021082F02LogPositive q11EdgeS003G021082F02LogValue q11EdgeS003G021082F02LogK_exact q11EdgeS003G021082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02LogArgument = N3.frac (615841352663664774134334517509111114684205241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (615841352663664774134334517509111114684205241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615841352663664774134334517509111114684205240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F02LogPositive.lo = N3.frac (3479970066765) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082F02LogPositive.hi = N3.frac (3479970066849) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082F02LogValue.lo = N3.frac (3479970066765) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082F02LogValue.hi = N3.frac (3479970066849) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3479970066765 : Int) * 1099511627776 = (3479970066765 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082F02LogPositive.lo = q11EdgeS003G021082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3479970066849 : Int) * 1099511627776 = (3479970066849 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082F02LogPositive.hi = q11EdgeS003G021082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082F02AtanMagnitude : Rat := ((24763948247504555734421 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082F02AtanReduced : Rat := ((1608794535850000000000 : Rat) / 24763948247504555734421)
def q11EdgeS003G021082F02AtanRatio : Rat := ((1608794535850000000000 : Rat) / 24763948247504555734421)
def q11EdgeS003G021082F02AtanDown : Rat := ((35714989411 : Rat) / 549755813888)
def q11EdgeS003G021082F02AtanUp : Rat := ((71429978823 : Rat) / 1099511627776)
def q11EdgeS003G021082F02AtanIndex : Nat := 0
theorem q11EdgeS003G021082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082F02AtanArgument = q11EdgeS003G021082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082F02AtanArgument = N3.frac (24763948247504555734421) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (24763948247504555734421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24763948247504555734421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082F02AtanMagnitude = N3.frac (24763948247504555734421) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24763948247504555734421 : Int) * 1608794535850000000000 = (24763948247504555734421 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082F02AtanArgument = q11EdgeS003G021082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082F02AtanMagnitude = q11EdgeS003G021082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G021082F02AtanMagnitude = N3.frac (24763948247504555734421) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (24763948247504555734421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23155153711654555734420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (24763948247504555734421 : Int) = (1608794535850000000000 : Int) * 1 * (24763948247504555734421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082F02AtanMagnitude) = N3.frac (1608794535850000000000) (24763948247504555734421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082F02AtanReduced = N3.frac (1608794535850000000000) (24763948247504555734421) := rfl
  have hInt14 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 24763948247504555734421 = (1608794535850000000000 : Int) * 24763948247504555734421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082F02AtanMagnitude) = q11EdgeS003G021082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082F02AtanIndex_exact : atIdx q11EdgeS003G021082F02AtanReduced = q11EdgeS003G021082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G021082F02AtanReduced = N3.frac (1608794535850000000000) (24763948247504555734421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24763948247504555734421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24763948247504555734420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1608794535850000000000 : Int) * 8 < (1 : Int) * 24763948247504555734421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11893591960704555734420 rfl
  have hBridge13 : q11EdgeS003G021082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G021082F02AtanIndex]
theorem q11EdgeS003G021082F02AtanRatio_exact : (q11EdgeS003G021082F02AtanReduced - (q11EdgeS003G021082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082F02AtanReduced * ((q11EdgeS003G021082F02AtanIndex : Rat) / 4)) = q11EdgeS003G021082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G021082F02AtanReduced = N3.frac (1608794535850000000000) (24763948247504555734421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G021082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G021082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G021082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 1 - (0 : Int) * 24763948247504555734421) * (24763948247504555734421 : Int) = (1608794535850000000000 : Int) * 24763948247504555734421 * 1 := rfl
  have hBridge16 : (q11EdgeS003G021082F02AtanReduced - ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1608794535850000000000) (24763948247504555734421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24763948247504555734421 * 1 := rfl
  have hBridge22 : (q11EdgeS003G021082F02AtanReduced * ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082F02AtanReduced * ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1608794535850000000000 : Int) * 1 * (24763948247504555734421 : Int) = (1608794535850000000000 : Int) * 24763948247504555734421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F02AtanReduced - ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F02AtanReduced * ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1608794535850000000000) (24763948247504555734421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082F02AtanRatio = N3.frac (1608794535850000000000) (24763948247504555734421) := rfl
  have hInt35 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24763948247504555734421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1608794535850000000000 : Int) * 24763948247504555734421 = (1608794535850000000000 : Int) * 24763948247504555734421 := rfl
  have hBridge38 : ((q11EdgeS003G021082F02AtanReduced - ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F02AtanReduced * ((q11EdgeS003G021082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082F02AtanDown_exact : rdn q11EdgeS003G021082F02AtanRatio = q11EdgeS003G021082F02AtanDown := by
  have hBridge1 : q11EdgeS003G021082F02AtanRatio = N3.frac (1608794535850000000000) (24763948247504555734421) := rfl
  have hInt2 : 0 < (24763948247504555734421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71429978822 : Int) * 24763948247504555734421 ≤ (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1213457311389313567938 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 < ((71429978822 : Int)+1) * 24763948247504555734421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23550490936115242166482 rfl
  have hBridge5 : (rdn q11EdgeS003G021082F02AtanRatio) = N3.frac (71429978822) 1099511627776 := root129_rdn_cert (71429978822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71429978822 : Int) * 549755813888 = (35714989411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082F02AtanRatio) = q11EdgeS003G021082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082F02AtanUp_exact : rup q11EdgeS003G021082F02AtanRatio = q11EdgeS003G021082F02AtanUp := by
  have hBridge1 : q11EdgeS003G021082F02AtanRatio = N3.frac (1608794535850000000000) (24763948247504555734421) := rfl
  have hInt2 : 0 < (24763948247504555734421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71429978823 : Int)-1) * 24763948247504555734421 < (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213457311389313567937 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 ≤ (71429978823 : Int) * 24763948247504555734421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23550490936115242166483 rfl
  have hBridge5 : (rup q11EdgeS003G021082F02AtanRatio) = N3.frac (71429978823) 1099511627776 := root129_rup_cert (71429978823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F02AtanUp = N3.frac (71429978823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71429978823 : Int) * 1099511627776 = (71429978823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082F02AtanRatio) = q11EdgeS003G021082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082F02AtanH0 : Rat := ((8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G021082F02AtanH1 : Rat := ((9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G021082F02AtanH2 : Rat := ((19074154811656500042352432331596040685289170100812270199035864168504253117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G021082F02AtanH3 : Rat := ((9013459269207711009782573572403134518905492485999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G021082F02AtanH4 : Rat := ((3313065959722579651299695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G021082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F02AtanP1 : Rat := ((1275560468627842126921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G021082F02AtanP2 : Rat := ((1627054509126080218885118054392685072940241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G021082F02AtanP3 : Rat := ((2075406412143906518632765433272880578040348709131716932570327961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G021082F02AtanP4 : Rat := ((2647306375667509858281372788387970288379391166608533183850705910932110394448757138081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G021082F02AtanP5 : Rat := ((3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G021082F02AtanP6 : Rat := ((4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G021082F02AtanH6_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 6 0 = q11EdgeS003G021082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082F02AtanH5_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 5 1 = q11EdgeS003G021082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1275560468627842126921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH6)) = q11EdgeS003G021082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F02AtanDown ^ 2) 5 0 q11EdgeS003G021082F02AtanH6 q11EdgeS003G021082F02AtanH5 q11EdgeS003G021082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd672d2bb416ad23 : q11EdgeS003G021082F02AtanH4 = N3.frac (3313065959722579651299695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanH4_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 4 2 = q11EdgeS003G021082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH4 = N3.frac (3313065959722579651299695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd672d2bb416ad23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1275560468627842126921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1275560468627842126921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH5) = N3.frac (-1275560468627842126921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1275560468627842126921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313065959722579651299695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH5)) = N3.frac (3313065959722579651299695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313065959722579651299695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313065959722579651299695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH5)) = q11EdgeS003G021082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F02AtanDown ^ 2) 4 1 q11EdgeS003G021082F02AtanH5 q11EdgeS003G021082F02AtanH4 q11EdgeS003G021082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7738452ed8c4569e : q11EdgeS003G021082F02AtanH3 = N3.frac (9013459269207711009782573572403134518905492485999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanH3_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 3 3 = q11EdgeS003G021082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH3 = N3.frac (9013459269207711009782573572403134518905492485999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7738452ed8c4569e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F02AtanH4 = N3.frac (3313065959722579651299695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd672d2bb416ad23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1275560468627842126921 : Int) * (3313065959722579651299695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4226015968178685228960904289838095030798589095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH4) = N3.frac (-4226015968178685228960904289838095030798589095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4226015968178685228960904289838095030798589095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9013459269207711009782573572403134518905492485999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH4)) = N3.frac (9013459269207711009782573572403134518905492485999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9013459269207711009782573572403134518905492485999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9013459269207711009782573572403134518905492485999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH4)) = q11EdgeS003G021082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F02AtanDown ^ 2) 3 2 q11EdgeS003G021082F02AtanH4 q11EdgeS003G021082F02AtanH3 q11EdgeS003G021082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f56201e5435ca117 : q11EdgeS003G021082F02AtanH2 = N3.frac (19074154811656500042352432331596040685289170100812270199035864168504253117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanH2_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 2 4 = q11EdgeS003G021082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH2 = N3.frac (19074154811656500042352432331596040685289170100812270199035864168504253117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f56201e5435ca117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F02AtanH3 = N3.frac (9013459269207711009782573572403134518905492485999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7738452ed8c4569e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1275560468627842126921 : Int) * (9013459269207711009782573572403134518905492485999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11497212329388555283342183727174773781060794008808266374930595973479079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH3) = N3.frac (-11497212329388555283342183727174773781060794008808266374930595973479079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11497212329388555283342183727174773781060794008808266374930595973479079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19074154811656500042352432331596040685289170100812270199035864168504253117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH3)) = N3.frac (19074154811656500042352432331596040685289170100812270199035864168504253117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19074154811656500042352432331596040685289170100812270199035864168504253117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19074154811656500042352432331596040685289170100812270199035864168504253117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH3)) = q11EdgeS003G021082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F02AtanDown ^ 2) 2 3 q11EdgeS003G021082F02AtanH3 q11EdgeS003G021082F02AtanH2 q11EdgeS003G021082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5089a3ea9bab2abf : q11EdgeS003G021082F02AtanH1 = N3.frac (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanH1_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 1 5 = q11EdgeS003G021082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH1 = N3.frac (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5089a3ea9bab2abf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F02AtanH2 = N3.frac (19074154811656500042352432331596040685289170100812270199035864168504253117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f56201e5435ca117
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1275560468627842126921 : Int) * (19074154811656500042352432331596040685289170100812270199035864168504253117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-24330237850236574975435931555674254538821479863558109507245575759058936929023942172211823862757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH2) = N3.frac (-24330237850236574975435931555674254538821479863558109507245575759058936929023942172211823862757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-24330237850236574975435931555674254538821479863558109507245575759058936929023942172211823862757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH2)) = N3.frac (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH2)) = q11EdgeS003G021082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F02AtanDown ^ 2) 1 4 q11EdgeS003G021082F02AtanH2 q11EdgeS003G021082F02AtanH1 q11EdgeS003G021082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bba739558336af7 : q11EdgeS003G021082F02AtanH0 = N3.frac (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanH0_exact : hsum (-q11EdgeS003G021082F02AtanDown ^ 2) 0 6 = q11EdgeS003G021082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge8 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (-1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F02AtanH0 = N3.frac (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bba739558336af7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F02AtanH1 = N3.frac (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5089a3ea9bab2abf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1275560468627842126921 : Int) * (9612642521871056960830228406826484700016349314362746379902258553282596466495350414376699154308123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12261506799949767578874033477956478007679867568931953291116637455366878783242565266284136220483939083625717924507279283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH1) = N3.frac (-12261506799949767578874033477956478007679867568931953291116637455366878783242565266284136220483939083625717924507279283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12261506799949767578874033477956478007679867568931953291116637455366878783242565266284136220483939083625717924507279283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH1)) = N3.frac (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F02AtanDown ^ 2)) * q11EdgeS003G021082F02AtanH1)) = q11EdgeS003G021082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F02AtanDown ^ 2) 0 5 q11EdgeS003G021082F02AtanH1 q11EdgeS003G021082F02AtanH0 q11EdgeS003G021082F02AtanH1_exact hBridge33
theorem q11EdgeS003G021082F02AtanP0_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa58511ffeb80dd4 : q11EdgeS003G021082F02AtanP1 = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanP1_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP1 = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa58511ffeb80dd4
  have hBridge2 : q11EdgeS003G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge10 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1275560468627842126921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02AtanP0 * (q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1275560468627842126921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1275560468627842126921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F02AtanP0 * (q11EdgeS003G021082F02AtanDown ^ 2)) = q11EdgeS003G021082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02AtanDown ^ 2) 0 q11EdgeS003G021082F02AtanP0 q11EdgeS003G021082F02AtanP1 q11EdgeS003G021082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c5b8108c7a4e5763 : q11EdgeS003G021082F02AtanP2 = N3.frac (1627054509126080218885118054392685072940241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanP2_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP2 = N3.frac (1627054509126080218885118054392685072940241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5b8108c7a4e5763
  have hBridge2 : q11EdgeS003G021082F02AtanP1 = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa58511ffeb80dd4
  have hBridge3 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge10 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1275560468627842126921 : Int) * (1275560468627842126921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1627054509126080218885118054392685072940241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02AtanP1 * (q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (1627054509126080218885118054392685072940241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1627054509126080218885118054392685072940241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1627054509126080218885118054392685072940241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F02AtanP1 * (q11EdgeS003G021082F02AtanDown ^ 2)) = q11EdgeS003G021082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02AtanDown ^ 2) 1 q11EdgeS003G021082F02AtanP1 q11EdgeS003G021082F02AtanP2 q11EdgeS003G021082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8eba85aea833224 : q11EdgeS003G021082F02AtanP3 = N3.frac (2075406412143906518632765433272880578040348709131716932570327961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanP3_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP3 = N3.frac (2075406412143906518632765433272880578040348709131716932570327961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8eba85aea833224
  have hBridge2 : q11EdgeS003G021082F02AtanP2 = N3.frac (1627054509126080218885118054392685072940241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5b8108c7a4e5763
  have hBridge3 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge10 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1627054509126080218885118054392685072940241 : Int) * (1275560468627842126921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2075406412143906518632765433272880578040348709131716932570327961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02AtanP2 * (q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (2075406412143906518632765433272880578040348709131716932570327961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2075406412143906518632765433272880578040348709131716932570327961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2075406412143906518632765433272880578040348709131716932570327961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F02AtanP2 * (q11EdgeS003G021082F02AtanDown ^ 2)) = q11EdgeS003G021082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02AtanDown ^ 2) 2 q11EdgeS003G021082F02AtanP2 q11EdgeS003G021082F02AtanP3 q11EdgeS003G021082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d389a74c23b8e764 : q11EdgeS003G021082F02AtanP4 = N3.frac (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanP4_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP4 = N3.frac (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d389a74c23b8e764
  have hBridge2 : q11EdgeS003G021082F02AtanP3 = N3.frac (2075406412143906518632765433272880578040348709131716932570327961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8eba85aea833224
  have hBridge3 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge10 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2075406412143906518632765433272880578040348709131716932570327961 : Int) * (1275560468627842126921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02AtanP3 * (q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F02AtanP3 * (q11EdgeS003G021082F02AtanDown ^ 2)) = q11EdgeS003G021082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02AtanDown ^ 2) 3 q11EdgeS003G021082F02AtanP3 q11EdgeS003G021082F02AtanP4 q11EdgeS003G021082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52b8c8bc2824d9c5 : q11EdgeS003G021082F02AtanP5 = N3.frac (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanP5_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP5 = N3.frac (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52b8c8bc2824d9c5
  have hBridge2 : q11EdgeS003G021082F02AtanP4 = N3.frac (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d389a74c23b8e764
  have hBridge3 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge10 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2647306375667509858281372788387970288379391166608533183850705910932110394448757138081 : Int) * (1275560468627842126921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02AtanP4 * (q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F02AtanP4 * (q11EdgeS003G021082F02AtanDown ^ 2)) = q11EdgeS003G021082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02AtanDown ^ 2) 4 q11EdgeS003G021082F02AtanP4 q11EdgeS003G021082F02AtanP5 q11EdgeS003G021082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d390083688b1b63 : q11EdgeS003G021082F02AtanP6 = N3.frac (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanP6_exact : (q11EdgeS003G021082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G021082F02AtanP6 = N3.frac (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d390083688b1b63
  have hBridge2 : q11EdgeS003G021082F02AtanP5 = N3.frac (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52b8c8bc2824d9c5
  have hBridge3 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35714989411 : Int) * (35714989411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1275560468627842126921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F02AtanDown ^ 2) = (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanDown) := pow_two q11EdgeS003G021082F02AtanDown
  have hBridge10 : (q11EdgeS003G021082F02AtanDown ^ 2) = N3.frac (1275560468627842126921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3376799361147923152734614780177736723752506874820517241012677422215764179017604232754820934825755924378601 : Int) * (1275560468627842126921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F02AtanP5 * (q11EdgeS003G021082F02AtanDown ^ 2)) = N3.frac (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F02AtanP5 * (q11EdgeS003G021082F02AtanDown ^ 2)) = q11EdgeS003G021082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F02AtanDown ^ 2) 5 q11EdgeS003G021082F02AtanP5 q11EdgeS003G021082F02AtanP6 q11EdgeS003G021082F02AtanP5_exact hBridge19
def q11EdgeS003G021082F02AtanSeries : QI := ⟨((1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Rat) / (45045 * 2 ^ 507)), ((1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G021082F02AtanShifted : QI := ⟨((1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Rat) / (45045 * 2 ^ 507)), ((1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G021082F02AtanPositive : QI := ⟨((542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G021082F02AtanValue : QI := ⟨((1655779083145 : Rat) / 1099511627776), ((1655779083147 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5694bacfa98a2eb6 : q11EdgeS003G021082F02AtanSeries.lo = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a039428bcbfddc9e : q11EdgeS003G021082F02AtanSeries.hi = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanSeries_exact : atser q11EdgeS003G021082F02AtanRatio = q11EdgeS003G021082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082F02AtanRatio q11EdgeS003G021082F02AtanDown q11EdgeS003G021082F02AtanUp q11EdgeS003G021082F02AtanH0 q11EdgeS003G021082F02AtanP6 q11EdgeS003G021082F02AtanSeries
    q11EdgeS003G021082F02AtanDown_exact q11EdgeS003G021082F02AtanUp_exact q11EdgeS003G021082F02AtanH0_exact q11EdgeS003G021082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02AtanDown = N3.frac (35714989411) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G021082F02AtanUp = N3.frac (71429978823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082F02AtanH0 = N3.frac (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bba739558336af7
  have hBridge7 : q11EdgeS003G021082F02AtanP6 = N3.frac (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d390083688b1b63
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35714989411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35714989411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35714989411 : Int) * (8725527387312489942536125899129891319406803113049485499793096907870164381263978859920943548462794953421652105205932236877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (311632118243256074045721734972386922586194791983924210544108498755479763439672371777804351130477487088918543155555727814445598709447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanH0) = N3.frac (311632118243256074045721734972386922586194791983924210544108498755479763439672371777804351130477487088918543155555727814445598709447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35714989411 : Int) * (4307311775568042767018786793117991459576927480472020524641187851341323917854151954101296362677137836191641020838745287098417521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) = N3.frac (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) / (13 : Rat)) = N3.frac (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((311632118243256074045721734972386922586194791983924210544108498755479763439672371777804351130477487088918543155555727814445598709447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanH0) - ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) / (13 : Rat))) = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((311632118243256074045721734972386922586194791983924210544108498755479763439672371777804351130477487088918543155555727814445598709447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (153835594454288255934071110354275712652378399504973122319334688685117225872882070883112757614386793431371911625969018267246136677371870131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1224405370387782525158610645205688436588733279390219284249871912546505882696335860276260580876305193005667510709909311440719704491812404977570471936846449099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanH0) + ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) / (13 : Rat))) = N3.frac (1224405370387782525158610645205688436588733279390219284249871912546505882696335860276260580876305193005667510709909311440719704491812404977570471936846449099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71429978823 : Int) * 549755813888 - (35714989411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G021082F02AtanUp - q11EdgeS003G021082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1224405370387782525158610645205688436588733279390219284249871912546505882696335860276260580876305193005667510709909311440719704491812404977570471936846449099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanH0) + ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F02AtanUp - q11EdgeS003G021082F02AtanDown)) = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082F02AtanSeries.lo = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5694bacfa98a2eb6
  have hBridge52 : q11EdgeS003G021082F02AtanSeries.hi = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a039428bcbfddc9e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanH0) - ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) / (13 : Rat))) = q11EdgeS003G021082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanH0) + ((q11EdgeS003G021082F02AtanDown * q11EdgeS003G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F02AtanUp - q11EdgeS003G021082F02AtanDown)) = q11EdgeS003G021082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a1931b003357f057 : q11EdgeS003G021082F02AtanShifted.lo = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33e96ad1a8193f8e : q11EdgeS003G021082F02AtanShifted.hi = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanShifted_exact : atanS q11EdgeS003G021082F02AtanReduced = q11EdgeS003G021082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082F02AtanReduced q11EdgeS003G021082F02AtanRatio q11EdgeS003G021082F02AtanIndex q11EdgeS003G021082F02AtanSeries q11EdgeS003G021082F02AtanShifted
    q11EdgeS003G021082F02AtanIndex_exact q11EdgeS003G021082F02AtanRatio_exact q11EdgeS003G021082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02AtanSeries.lo = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5694bacfa98a2eb6
  have hBridge5 : q11EdgeS003G021082F02AtanSeries.hi = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a039428bcbfddc9e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G021082F02AtanSeries.lo) = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G021082F02AtanSeries.hi) = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G021082F02AtanShifted.lo = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1931b003357f057
  have hBridge17 : q11EdgeS003G021082F02AtanShifted.hi = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33e96ad1a8193f8e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G021082F02AtanSeries.lo) = q11EdgeS003G021082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G021082F02AtanSeries.hi) = q11EdgeS003G021082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G021082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0739a8f32cd9f84d : q11EdgeS003G021082F02AtanPositive.lo = N3.frac (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e570caff1edf52fa : q11EdgeS003G021082F02AtanPositive.hi = N3.frac (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F02AtanPositive_exact : atanP q11EdgeS003G021082F02AtanMagnitude = q11EdgeS003G021082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082F02AtanMagnitude q11EdgeS003G021082F02AtanReduced q11EdgeS003G021082F02AtanShifted q11EdgeS003G021082F02AtanPositive
    q11EdgeS003G021082F02AtanReduced_exact q11EdgeS003G021082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02AtanMagnitude = N3.frac (24763948247504555734421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (24763948247504555734421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23155153711654555734420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082F02AtanShifted.lo = N3.frac (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1931b003357f057
  have hBridge24 : q11EdgeS003G021082F02AtanShifted.hi = N3.frac (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33e96ad1a8193f8e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1224405370404947950384316684031687465789909204224502194813390421517508168493006376630647341418092203309927153756893491630217233950836508256925152211702630859 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F02AtanShifted.hi) = N3.frac (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1224405370387781459077941076988074813475938524259530603267563343082768209706943272413885281803553973034257243009430832033372136526515812961843297749786441269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F02AtanShifted.lo) = N3.frac (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082F02AtanPositive.lo = N3.frac (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0739a8f32cd9f84d
  have hBridge46 : q11EdgeS003G021082F02AtanPositive.hi = N3.frac (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e570caff1edf52fa
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F02AtanShifted.hi) = q11EdgeS003G021082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F02AtanShifted.lo) = q11EdgeS003G021082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082F02AtanValue_exact : atanI q11EdgeS003G021082F02AtanArgument = q11EdgeS003G021082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082F02AtanArgument q11EdgeS003G021082F02AtanMagnitude q11EdgeS003G021082F02AtanPositive q11EdgeS003G021082F02AtanValue
    q11EdgeS003G021082F02AtanMagnitude_exact q11EdgeS003G021082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02AtanArgument = N3.frac (24763948247504555734421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (24763948247504555734421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24763948247504555734421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F02AtanPositive.lo = N3.frac (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0739a8f32cd9f84d
  have hBridge10 : q11EdgeS003G021082F02AtanPositive.hi = N3.frac (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e570caff1edf52fa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1655779083145 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 228347711400462783671025923488399096884006329554803905277792374083781291705292872589023206075618338478055139507040943958975024425755100843124980599450705742201263275114496 rfl
  have hInt13 : (542109528389444124602910674278946353131861968948523784623774928219288669373768076681296697075610420352802642507941407570168994175674830891879418867510309174435819573538721 : Int) * 1099511627776 < ((1655779083145 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131637347028935923689189237384645834296654414986235775977761482546810375431056163848273916260368850874634535020610285041538137979297163634626932304024494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G021082F02AtanPositive.lo) = N3.frac (1655779083145) 1099511627776 := root129_rdn_cert (1655779083145 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1655779083147 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 228370070711585034781807586383538777567923304369078679765669487797798817634535577854550338684756669451002990713113411512979043417223672526999987817891647210190240871350271 rfl
  have hInt17 : (542109528389771549441944631382685690043181833662133004784931586556914292408991446554521563591806276677637251112088511554286818338419301470458222443167699967459039587274847 : Int) * 1099511627776 ≤ (1655779083147 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131614987717813672578407574489506153612737440171961001489884368832792849501813458582746783651230519901686683814537817487534118987828591950751925085583552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G021082F02AtanPositive.hi) = N3.frac (1655779083147) 1099511627776 := root129_rup_cert (1655779083147 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082F02AtanValue.lo = N3.frac (1655779083145) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082F02AtanValue.hi = N3.frac (1655779083147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655779083145 : Int) * 1099511627776 = (1655779083145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082F02AtanPositive.lo) = q11EdgeS003G021082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655779083147 : Int) * 1099511627776 = (1655779083147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082F02AtanPositive.hi) = q11EdgeS003G021082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082F02 : EV := ⟨⟨((3633165918671 : Rat) / 1099511627776), ((908291479719 : Rat) / 274877906944)⟩, ⟨((3479970066765 : Rat) / 2199023255552), ((3479970066849 : Rat) / 2199023255552)⟩, ⟨((1655779083145 : Rat) / 1099511627776), ((1655779083147 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082F02AtU_exact : edge q11EdgeS003G021082F02U q11EdgeS003G021082Y = q11EdgeS003G021082F02 := by
  refine q11Edge082_exact q11EdgeS003G021082F02U q11EdgeS003G021082Y q11EdgeS003G021082F02LogArgument q11EdgeS003G021082F02AtanArgument q11EdgeS003G021082F02LogValue q11EdgeS003G021082F02AtanValue q11EdgeS003G021082F02
    q11EdgeS003G021082F02LogArgument_exact q11EdgeS003G021082F02AtanArgument_exact q11EdgeS003G021082F02LogValue_exact q11EdgeS003G021082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F02U = N3.frac (24763948247504555734421) (5098709782749406645000) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (5098709782749406645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5098709782749406644999 rfl
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (24763948247504555734421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24763948247504555734421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082F02LogValue.lo = N3.frac (3479970066765) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082F02LogValue.hi = N3.frac (3479970066849) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3479970066765 : Int) * (2199023255552 : Int) = (3479970066765 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) = N3.frac (3479970066765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3479970066849 : Int) * (2199023255552 : Int) = (3479970066849 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) = N3.frac (3479970066849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082F02AtanValue.lo = N3.frac (1655779083145) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082F02AtanValue.hi = N3.frac (1655779083147) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3479970066765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1280946811213 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) - (1 : Rat)) = N3.frac (1280946811213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24763948247504555734421 : Int) * (1280946811213 : Int) * (11212181385576430849884201943040000 : Int) = (31721300540684720352696813252862673 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) - (1 : Rat))) = N3.frac (31721300540684720352696813252862673) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1655779083145 : Int) * (8759516707481586601472032768 : Int) = (4162200533653748176950390625 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.lo) = N3.frac (4162200533653748176950390625) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31721300540684720352696813252862673 : Int) * 8759516707481586601472032768 + (4162200533653748176950390625 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (37048917223761518019193313252862673 : Int) * 11212181385576430849884201943040000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.lo)) = N3.frac (37048917223761518019193313252862673) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3479970066849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1280946811297 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) - (1 : Rat)) = N3.frac (1280946811297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24763948247504555734421 : Int) * (1280946811297 : Int) * (11212181385576430849884201943040000 : Int) = (31721300542764892005487195934554037 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) - (1 : Rat))) = N3.frac (31721300542764892005487195934554037) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1655779083147 : Int) * (8759516707481586601472032768 : Int) = (4162200533658775659874921875 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.hi) = N3.frac (4162200533658775659874921875) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31721300542764892005487195934554037 : Int) * 8759516707481586601472032768 + (4162200533658775659874921875 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (37048917225848124850127095934554037 : Int) * 11212181385576430849884201943040000 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.hi)) = N3.frac (37048917225848124850127095934554037) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3633165918671 : Int) * 11212181385576430849884201943040000 ≤ (37048917223761518019193313252862673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2630445307153218715106267520565248 rfl
  have hInt80 : (37048917223761518019193313252862673 : Int) * 1099511627776 < ((3633165918671 : Int)+1) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8581736078423212134777934422474751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.lo))) = N3.frac (3633165918671) 1099511627776 := root129_rdn_cert (3633165918671 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3633165918876 : Int)-1) * 11212181385576430849884201943040000 < (37048917225848124850127095934554037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9593915858085551754239175622131711 rfl
  have hInt84 : (37048917225848124850127095934554037 : Int) * 1099511627776 ≤ (3633165918876 : Int) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1618265527490879095645026320908288 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.hi))) = N3.frac (3633165918876) 1099511627776 := root129_rup_cert (3633165918876 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082F02.g.lo = N3.frac (3633165918671) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3633165918671 : Int) * 1099511627776 = (3633165918671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.lo))) = q11EdgeS003G021082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082F02.g.hi = N3.frac (908291479719) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3633165918876 : Int) * 274877906944 = (908291479719 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F02AtanValue.hi))) = q11EdgeS003G021082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082F02.l.lo = N3.frac (3479970066765) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3479970066765 : Int) * 2199023255552 = (3479970066765 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.lo) = q11EdgeS003G021082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082F02.l.hi = N3.frac (3479970066849) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3479970066849 : Int) * 2199023255552 = (3479970066849 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F02LogValue.hi) = q11EdgeS003G021082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082F02.a.lo = N3.frac (1655779083145) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655779083145 : Int) * 1099511627776 = (1655779083145 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082F02AtanValue.lo = q11EdgeS003G021082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082F02.a.hi = N3.frac (1655779083147) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655779083147 : Int) * 1099511627776 = (1655779083147 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082F02AtanValue.hi = q11EdgeS003G021082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082F02_exact : edge (q11EdgeS003G021082X + frequencyEdge 2) q11EdgeS003G021082Y = q11EdgeS003G021082F02 := by
  rw [q11EdgeS003G021082F02U_exact]
  exact q11EdgeS003G021082F02AtU_exact

end Li2Lean.P0.Q11Data
end
