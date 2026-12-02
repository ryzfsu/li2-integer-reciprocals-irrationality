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
def q11EdgeS003G021082F00U : Rat := ((14566528682005742444421 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082F00LogArgument : Rat := ((214771977702276769021949107741911928274025241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082F00AtanArgument : Rat := ((14566528682005742444421 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082F00U_exact : q11EdgeS003G021082X + frequencyEdge 0 = q11EdgeS003G021082F00U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 2 + (1 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (14566528682005742444421 : Int) * 5098709782749406645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G021082X + frequencyEdge 0) = N3.frac (14566528682005742444421) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082F00U = N3.frac (14566528682005742444421) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14566528682005742444421 : Int) * 5098709782749406645000 = (14566528682005742444421 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X + frequencyEdge 0) = q11EdgeS003G021082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082F00LogArgument_exact : q11EdgeS003G021082F00U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082F00LogArgument := by
  have hBridge1 : q11EdgeS003G021082F00U = N3.frac (14566528682005742444421) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14566528682005742444421 : Int) * (14566528682005742444421 : Int) * (25996841448704501507676213099570156025000000 : Int) = (212183757843695952086726607741911928274025241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082F00U * q11EdgeS003G021082F00U) = N3.frac (212183757843695952086726607741911928274025241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00U ^ 2) = (q11EdgeS003G021082F00U * q11EdgeS003G021082F00U) := pow_two q11EdgeS003G021082F00U
  have hBridge8 : (q11EdgeS003G021082F00U ^ 2) = N3.frac (212183757843695952086726607741911928274025241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((212183757843695952086726607741911928274025241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (214771977702276769021949107741911928274025241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082F00U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (214771977702276769021949107741911928274025241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082F00LogArgument = N3.frac (214771977702276769021949107741911928274025241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214771977702276769021949107741911928274025241 : Int) * 25996841448704501507676213099570156025000000 = (214771977702276769021949107741911928274025241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082F00U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082F00AtanArgument_exact : q11EdgeS003G021082F00U / q11EdgeS003G021082Y = q11EdgeS003G021082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G021082F00U = N3.frac (14566528682005742444421) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14566528682005742444421 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (14566528682005742444421 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082F00U / q11EdgeS003G021082Y) = N3.frac (14566528682005742444421) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082F00AtanArgument = N3.frac (14566528682005742444421) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14566528682005742444421 : Int) * 1608794535850000000000 = (14566528682005742444421 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082F00U / q11EdgeS003G021082Y) = q11EdgeS003G021082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082F00LogK : Int := 3
def q11EdgeS003G021082F00LogDown : Rat := ((1135447008389 : Rat) / 1099511627776)
def q11EdgeS003G021082F00LogUp : Rat := ((567723504195 : Rat) / 549755813888)
def q11EdgeS003G021082F00LogY : Rat := ((35935380613 : Rat) / 2234958636165)
theorem q11EdgeS003G021082F00LogK_exact : logRed q11EdgeS003G021082F00LogArgument = q11EdgeS003G021082F00LogK := by
  have hBridge1 : q11EdgeS003G021082F00LogArgument = N3.frac (214771977702276769021949107741911928274025241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10231451204317720203538862318209235584431639 : Int) * 214771977702276769021949107741911928274025241 + (84526768925044257640931930696536826563616149 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082F00LogArgument.num = (214771977702276769021949107741911928274025241 : Int) ∧ q11EdgeS003G021082F00LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (-10231451204317720203538862318209235584431639) (84526768925044257640931930696536826563616149) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 214771977702276769021949107741911928274025241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214771977702276769021949107741911928274025241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214771977702276769021949107741911928274025241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207974731589636012061409704796561248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214771977702276769021949107741911928274025241 : Int) * 1 * (207974731589636012061409704796561248200000000 : Int) = (214771977702276769021949107741911928274025241 : Int) * 25996841448704501507676213099570156025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082F00LogArgument / pow2z (3 : Int)) = N3.frac (214771977702276769021949107741911928274025241) (207974731589636012061409704796561248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (207974731589636012061409704796561248200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207974731589636012061409704796561248199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214771977702276769021949107741911928274025241 : Int) * 3 ≤ (4 : Int) * 207974731589636012061409704796561248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187582993251713741179791495960509207977924277 rfl
  have hBridge42 : (q11EdgeS003G021082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (207974731589636012061409704796561248200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207974731589636012061409704796561248199999999 rfl
  have hInt45 : (2 : Int) * 207974731589636012061409704796561248200000000 ≤ (214771977702276769021949107741911928274025241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228366469927558282943027913632613288422075723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G021082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214771977702276769021949107741911928274025241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G021082F00LogDown_exact : rdn (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK) = q11EdgeS003G021082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogArgument = N3.frac (214771977702276769021949107741911928274025241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (207974731589636012061409704796561248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214771977702276769021949107741911928274025241 : Int) * 1 * (207974731589636012061409704796561248200000000 : Int) = (214771977702276769021949107741911928274025241 : Int) * 25996841448704501507676213099570156025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK) = N3.frac (214771977702276769021949107741911928274025241) (207974731589636012061409704796561248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207974731589636012061409704796561248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1135447008389 : Int) * 207974731589636012061409704796561248200000000 ≤ (214771977702276769021949107741911928274025241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143642316045264660233294831706739761820694016 rfl
  have hInt18 : (214771977702276769021949107741911928274025241 : Int) * 1099511627776 < ((1135447008389 : Int)+1) * 207974731589636012061409704796561248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64332415544371351828114873089821486379305983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK)) = N3.frac (1135447008389) 1099511627776 := root129_rdn_cert (1135447008389 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F00LogDown = N3.frac (1135447008389) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1135447008389 : Int) * 1099511627776 = (1135447008389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK)) = q11EdgeS003G021082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F00LogUp_exact : rup (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK) = q11EdgeS003G021082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogArgument = N3.frac (214771977702276769021949107741911928274025241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (207974731589636012061409704796561248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214771977702276769021949107741911928274025241 : Int) * 1 * (207974731589636012061409704796561248200000000 : Int) = (214771977702276769021949107741911928274025241 : Int) * 25996841448704501507676213099570156025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK) = N3.frac (214771977702276769021949107741911928274025241) (207974731589636012061409704796561248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207974731589636012061409704796561248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1135447008390 : Int)-1) * 207974731589636012061409704796561248200000000 < (214771977702276769021949107741911928274025241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143642316045264660233294831706739761820694015 rfl
  have hInt18 : (214771977702276769021949107741911928274025241 : Int) * 1099511627776 ≤ (1135447008390 : Int) * 207974731589636012061409704796561248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64332415544371351828114873089821486379305984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK)) = N3.frac (1135447008390) 1099511627776 := root129_rup_cert (1135447008390 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F00LogUp = N3.frac (567723504195) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1135447008390 : Int) * 549755813888 = (567723504195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082F00LogArgument / pow2z q11EdgeS003G021082F00LogK)) = q11EdgeS003G021082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F00LogY_exact : logCoordinate q11EdgeS003G021082F00LogDown = q11EdgeS003G021082F00LogY := by
  have hBridge1 : q11EdgeS003G021082F00LogDown = N3.frac (1135447008389) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1135447008389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (35935380613 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082F00LogDown - (1 : Rat)) = N3.frac (35935380613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1135447008389 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2234958636165 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082F00LogDown + (1 : Rat)) = N3.frac (2234958636165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35935380613 : Int) * 1099511627776 * (2234958636165 : Int) = (35935380613 : Int) * 1099511627776 * (2234958636165 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082F00LogDown - (1 : Rat)) / (q11EdgeS003G021082F00LogDown + (1 : Rat))) = N3.frac (35935380613) (2234958636165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082F00LogDown = ((q11EdgeS003G021082F00LogDown - (1 : Rat)) / (q11EdgeS003G021082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082F00LogDown = N3.frac (35935380613) (2234958636165) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt23 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35935380613 : Int) * 2234958636165 = (35935380613 : Int) * 2234958636165 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082F00LogDown = q11EdgeS003G021082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082F00LogH0 : Rat := ((7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996 : Rat) / 7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125)
def q11EdgeS003G021082F00LogH1 : Rat := ((484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559 : Rat) / 1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125)
def q11EdgeS003G021082F00LogH2 : Rat := ((58170651252037367005980916163506306857422824639670610187109336363694189536 : Rat) / 290799545840869182159802038930200652400483364582321375944900336357494703125)
def q11EdgeS003G021082F00LogH3 : Rat := ((8318481218867200830589301587157523271796866479719 : Rat) / 58217659859893155707132116146547538635544383468125)
def q11EdgeS003G021082F00LogH4 : Rat := ((185040617250073723539668 : Rat) / 1665013368456172281969075)
def q11EdgeS003G021082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F00LogP1 : Rat := ((1291351579801176255769 : Rat) / 4995040105368516845907225)
def q11EdgeS003G021082F00LogP2 : Rat := ((1667588902654993687531095411310034105781361 : Rat) / 24950425654239923874485192634234659415233307200625)
def q11EdgeS003G021082F00LogP3 : Rat := ((2153443563902436023819375936761360364437083696208619882128921609 : Rat) / 124628376788943935211343730970085993885921441963852018262100144153212015625)
def q11EdgeS003G021082F00LogP4 : Rat := ((2780852748258086012842837706313058564572527098108781617300073939616390142244335012321 : Rat) / 622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625)
def q11EdgeS003G021082F00LogP5 : Rat := ((3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849 : Rat) / 3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625)
def q11EdgeS003G021082F00LogP6 : Rat := ((4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881 : Rat) / 15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625)
theorem q11EdgeS003G021082F00LogH6_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 6 0 = q11EdgeS003G021082F00LogH6 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082F00LogH5_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 5 1 = q11EdgeS003G021082F00LogH5 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1291351579801176255769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4995040105368516845907225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH6)) = q11EdgeS003G021082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 5 0 q11EdgeS003G021082F00LogH6 q11EdgeS003G021082F00LogH5 q11EdgeS003G021082F00LogH6_exact hBridge32
theorem q11EdgeS003G021082F00LogH4_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 4 2 = q11EdgeS003G021082F00LogH4 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH4 = N3.frac (185040617250073723539668) (1665013368456172281969075) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1291351579801176255769 : Int) * (1 : Int) * (4995040105368516845907225 : Int) = (117395598163743295979 : Int) * 4995040105368516845907225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH5) = N3.frac (117395598163743295979) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1665013368456172281969075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4995040105368516845907225 + (117395598163743295979 : Int) * 9) * (1665013368456172281969075 : Int) = (185040617250073723539668 : Int) * 9 * 4995040105368516845907225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH5)) = N3.frac (185040617250073723539668) (1665013368456172281969075) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1665013368456172281969075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1665013368456172281969075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185040617250073723539668 : Int) * 1665013368456172281969075 = (185040617250073723539668 : Int) * 1665013368456172281969075 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH5)) = q11EdgeS003G021082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 4 1 q11EdgeS003G021082F00LogH5 q11EdgeS003G021082F00LogH4 q11EdgeS003G021082F00LogH5_exact hBridge32
theorem q11EdgeS003G021082F00LogH3_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 3 3 = q11EdgeS003G021082F00LogH3 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH3 = N3.frac (8318481218867200830589301587157523271796866479719) (58217659859893155707132116146547538635544383468125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F00LogH4 = N3.frac (185040617250073723539668) (1665013368456172281969075) := rfl
  have hInt19 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1665013368456172281969075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8316808551413307958161730878078219805077769066875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1291351579801176255769 : Int) * (185040617250073723539668 : Int) * (8316808551413307958161730878078219805077769066875 : Int) = (238952493413267489652958439900495245585344692 : Int) * 4995040105368516845907225 * 1665013368456172281969075 := rfl
  have hBridge23 : ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH4) = N3.frac (238952493413267489652958439900495245585344692) (8316808551413307958161730878078219805077769066875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8316808551413307958161730878078219805077769066875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58217659859893155707132116146547538635544383468125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8316808551413307958161730878078219805077769066875 + (238952493413267489652958439900495245585344692 : Int) * 7) * (58217659859893155707132116146547538635544383468125 : Int) = (8318481218867200830589301587157523271796866479719 : Int) * 7 * 8316808551413307958161730878078219805077769066875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH4)) = N3.frac (8318481218867200830589301587157523271796866479719) (58217659859893155707132116146547538635544383468125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58217659859893155707132116146547538635544383468125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58217659859893155707132116146547538635544383468125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8318481218867200830589301587157523271796866479719 : Int) * 58217659859893155707132116146547538635544383468125 = (8318481218867200830589301587157523271796866479719 : Int) * 58217659859893155707132116146547538635544383468125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH4)) = q11EdgeS003G021082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 3 2 q11EdgeS003G021082F00LogH4 q11EdgeS003G021082F00LogH3 q11EdgeS003G021082F00LogH4_exact hBridge32
theorem q11EdgeS003G021082F00LogH2_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 2 4 = q11EdgeS003G021082F00LogH2 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH2 = N3.frac (58170651252037367005980916163506306857422824639670610187109336363694189536) (290799545840869182159802038930200652400483364582321375944900336357494703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F00LogH3 = N3.frac (8318481218867200830589301587157523271796866479719) (58217659859893155707132116146547538635544383468125) := rfl
  have hInt19 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58217659859893155707132116146547538635544383468125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1291351579801176255769 : Int) * (8318481218867200830589301587157523271796866479719 : Int) * (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) = (10742083863530574020508377466176377326151723206334998129269092195248911 : Int) * 4995040105368516845907225 * 58217659859893155707132116146547538635544383468125 := rfl
  have hBridge23 : ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH3) = N3.frac (10742083863530574020508377466176377326151723206334998129269092195248911) (290799545840869182159802038930200652400483364582321375944900336357494703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 290799545840869182159802038930200652400483364582321375944900336357494703125 + (10742083863530574020508377466176377326151723206334998129269092195248911 : Int) * 5) * (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) = (58170651252037367005980916163506306857422824639670610187109336363694189536 : Int) * 5 * 290799545840869182159802038930200652400483364582321375944900336357494703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH3)) = N3.frac (58170651252037367005980916163506306857422824639670610187109336363694189536) (290799545840869182159802038930200652400483364582321375944900336357494703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58170651252037367005980916163506306857422824639670610187109336363694189536 : Int) * 290799545840869182159802038930200652400483364582321375944900336357494703125 = (58170651252037367005980916163506306857422824639670610187109336363694189536 : Int) * 290799545840869182159802038930200652400483364582321375944900336357494703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH3)) = q11EdgeS003G021082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 2 3 q11EdgeS003G021082F00LogH3 q11EdgeS003G021082F00LogH2 q11EdgeS003G021082F00LogH3_exact hBridge32
theorem q11EdgeS003G021082F00LogH1_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 1 5 = q11EdgeS003G021082F00LogH1 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH1 = N3.frac (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559) (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F00LogH2 = N3.frac (58170651252037367005980916163506306857422824639670610187109336363694189536) (290799545840869182159802038930200652400483364582321375944900336357494703125) := rfl
  have hInt19 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290799545840869182159802038930200652400483364582321375944900336357494703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1291351579801176255769 : Int) * (58170651252037367005980916163506306857422824639670610187109336363694189536 : Int) * (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) = (75118762392381725415927548162339579777737767595725936074708303010078416547725785745393499433184 : Int) * 4995040105368516845907225 * 290799545840869182159802038930200652400483364582321375944900336357494703125 := rfl
  have hBridge23 : ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH2) = N3.frac (75118762392381725415927548162339579777737767595725936074708303010078416547725785745393499433184) (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 + (75118762392381725415927548162339579777737767595725936074708303010078416547725785745393499433184 : Int) * 3) * (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) = (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559 : Int) * 3 * 1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH2)) = N3.frac (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559) (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559 : Int) * 1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 = (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559 : Int) * 1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH2)) = q11EdgeS003G021082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 1 4 q11EdgeS003G021082F00LogH2 q11EdgeS003G021082F00LogH1 q11EdgeS003G021082F00LogH2_exact hBridge32
theorem q11EdgeS003G021082F00LogH0_exact : hsum (q11EdgeS003G021082F00LogY ^ 2) 0 6 = q11EdgeS003G021082F00LogH0 := by
  have hBridge1 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt2 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge6 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge8 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F00LogH0 = N3.frac (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996) (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F00LogH1 = N3.frac (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559) (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125) := rfl
  have hInt19 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1291351579801176255769 : Int) * (484260250128423063182513362334784550057654421728279372505557970638391990256533984411333651055292559 : Int) * (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) = (625350239038251889436404786804574928051950096217646399316971217226722873696968709233386923204262370491872329010506522871 : Int) * 4995040105368516845907225 * 1452555394098092044371292304359866631433630051882050939708449787006145735519958775876764772667578125 := rfl
  have hBridge23 : ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH1) = N3.frac (625350239038251889436404786804574928051950096217646399316971217226722873696968709233386923204262370491872329010506522871) (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 + (625350239038251889436404786804574928051950096217646399316971217226722873696968709233386923204262370491872329010506522871 : Int) * 1) * (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) = (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996 : Int) * 1 * 7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH1)) = N3.frac (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996) (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996 : Int) * 7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 = (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996 : Int) * 7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F00LogY ^ 2) * q11EdgeS003G021082F00LogH1)) = q11EdgeS003G021082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 0 5 q11EdgeS003G021082F00LogH1 q11EdgeS003G021082F00LogH0 q11EdgeS003G021082F00LogH1_exact hBridge32
theorem q11EdgeS003G021082F00LogP0_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F00LogP0 := by
  have hBridge1 : q11EdgeS003G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082F00LogP1_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F00LogP1 := by
  have hBridge1 : q11EdgeS003G021082F00LogP1 = N3.frac (1291351579801176255769) (4995040105368516845907225) := rfl
  have hBridge2 : q11EdgeS003G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt4 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge8 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge10 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1291351579801176255769 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 1 * 4995040105368516845907225 := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogP0 * (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1291351579801176255769 : Int) * 4995040105368516845907225 = (1291351579801176255769 : Int) * 4995040105368516845907225 := rfl
  have hBridge19 : (q11EdgeS003G021082F00LogP0 * (q11EdgeS003G021082F00LogY ^ 2)) = q11EdgeS003G021082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 0 q11EdgeS003G021082F00LogP0 q11EdgeS003G021082F00LogP1 q11EdgeS003G021082F00LogP0_exact hBridge19
theorem q11EdgeS003G021082F00LogP2_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F00LogP2 := by
  have hBridge1 : q11EdgeS003G021082F00LogP2 = N3.frac (1667588902654993687531095411310034105781361) (24950425654239923874485192634234659415233307200625) := rfl
  have hBridge2 : q11EdgeS003G021082F00LogP1 = N3.frac (1291351579801176255769) (4995040105368516845907225) := rfl
  have hBridge3 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt4 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge8 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge10 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge9.trans hBridge8
  have hInt11 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24950425654239923874485192634234659415233307200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1291351579801176255769 : Int) * (1291351579801176255769 : Int) * (24950425654239923874485192634234659415233307200625 : Int) = (1667588902654993687531095411310034105781361 : Int) * 4995040105368516845907225 * 4995040105368516845907225 := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogP1 * (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (1667588902654993687531095411310034105781361) (24950425654239923874485192634234659415233307200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24950425654239923874485192634234659415233307200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24950425654239923874485192634234659415233307200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1667588902654993687531095411310034105781361 : Int) * 24950425654239923874485192634234659415233307200625 = (1667588902654993687531095411310034105781361 : Int) * 24950425654239923874485192634234659415233307200625 := rfl
  have hBridge19 : (q11EdgeS003G021082F00LogP1 * (q11EdgeS003G021082F00LogY ^ 2)) = q11EdgeS003G021082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 1 q11EdgeS003G021082F00LogP1 q11EdgeS003G021082F00LogP2 q11EdgeS003G021082F00LogP1_exact hBridge19
theorem q11EdgeS003G021082F00LogP3_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F00LogP3 := by
  have hBridge1 : q11EdgeS003G021082F00LogP3 = N3.frac (2153443563902436023819375936761360364437083696208619882128921609) (124628376788943935211343730970085993885921441963852018262100144153212015625) := rfl
  have hBridge2 : q11EdgeS003G021082F00LogP2 = N3.frac (1667588902654993687531095411310034105781361) (24950425654239923874485192634234659415233307200625) := rfl
  have hBridge3 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt4 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge8 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge10 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge9.trans hBridge8
  have hInt11 : (24950425654239923874485192634234659415233307200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124628376788943935211343730970085993885921441963852018262100144153212015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1667588902654993687531095411310034105781361 : Int) * (1291351579801176255769 : Int) * (124628376788943935211343730970085993885921441963852018262100144153212015625 : Int) = (2153443563902436023819375936761360364437083696208619882128921609 : Int) * 24950425654239923874485192634234659415233307200625 * 4995040105368516845907225 := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogP2 * (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (2153443563902436023819375936761360364437083696208619882128921609) (124628376788943935211343730970085993885921441963852018262100144153212015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124628376788943935211343730970085993885921441963852018262100144153212015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124628376788943935211343730970085993885921441963852018262100144153212015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2153443563902436023819375936761360364437083696208619882128921609 : Int) * 124628376788943935211343730970085993885921441963852018262100144153212015625 = (2153443563902436023819375936761360364437083696208619882128921609 : Int) * 124628376788943935211343730970085993885921441963852018262100144153212015625 := rfl
  have hBridge19 : (q11EdgeS003G021082F00LogP2 * (q11EdgeS003G021082F00LogY ^ 2)) = q11EdgeS003G021082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 2 q11EdgeS003G021082F00LogP2 q11EdgeS003G021082F00LogP3 q11EdgeS003G021082F00LogP2_exact hBridge19
theorem q11EdgeS003G021082F00LogP4_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F00LogP4 := by
  have hBridge1 : q11EdgeS003G021082F00LogP4 = N3.frac (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321) (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625) := rfl
  have hBridge2 : q11EdgeS003G021082F00LogP3 = N3.frac (2153443563902436023819375936761360364437083696208619882128921609) (124628376788943935211343730970085993885921441963852018262100144153212015625) := rfl
  have hBridge3 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt4 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge8 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge10 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge9.trans hBridge8
  have hInt11 : (124628376788943935211343730970085993885921441963852018262100144153212015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2153443563902436023819375936761360364437083696208619882128921609 : Int) * (1291351579801176255769 : Int) * (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 : Int) = (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321 : Int) * 124628376788943935211343730970085993885921441963852018262100144153212015625 * 4995040105368516845907225 := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogP3 * (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321) (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321 : Int) * 622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 = (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321 : Int) * 622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 := rfl
  have hBridge19 : (q11EdgeS003G021082F00LogP3 * (q11EdgeS003G021082F00LogY ^ 2)) = q11EdgeS003G021082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 3 q11EdgeS003G021082F00LogP3 q11EdgeS003G021082F00LogP4 q11EdgeS003G021082F00LogP3_exact hBridge19
theorem q11EdgeS003G021082F00LogP5_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F00LogP5 := by
  have hBridge1 : q11EdgeS003G021082F00LogP5 = N3.frac (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849) (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625) := rfl
  have hBridge2 : q11EdgeS003G021082F00LogP4 = N3.frac (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321) (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625) := rfl
  have hBridge3 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt4 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge8 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge10 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge9.trans hBridge8
  have hInt11 : (622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2780852748258086012842837706313058564572527098108781617300073939616390142244335012321 : Int) * (1291351579801176255769 : Int) * (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 : Int) = (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849 : Int) * 622523740327753733301982416154228556328698593663736117017907051574062458079982332518613474000390625 * 4995040105368516845907225 := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogP4 * (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849) (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849 : Int) * 3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 = (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849 : Int) * 3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 := rfl
  have hBridge19 : (q11EdgeS003G021082F00LogP4 * (q11EdgeS003G021082F00LogY ^ 2)) = q11EdgeS003G021082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 4 q11EdgeS003G021082F00LogP4 q11EdgeS003G021082F00LogP5 q11EdgeS003G021082F00LogP4_exact hBridge19
theorem q11EdgeS003G021082F00LogP6_exact : (q11EdgeS003G021082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F00LogP6 := by
  have hBridge1 : q11EdgeS003G021082F00LogP6 = N3.frac (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881) (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625) := rfl
  have hBridge2 : q11EdgeS003G021082F00LogP5 = N3.frac (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849) (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625) := rfl
  have hBridge3 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hInt4 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge8 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge10 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge9.trans hBridge8
  have hInt11 : (3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3591058589657522064896759639535881206673034642677698027771708775947345578335969072312945444381611262329849 : Int) * (1291351579801176255769 : Int) * (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 : Int) = (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881 : Int) * 3109531049481146227694828416747435877139625376290137579349619332167318269795289554370778621992438270373328215842582509765625 * 4995040105368516845907225 := rfl
  have hBridge15 : (q11EdgeS003G021082F00LogP5 * (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881) (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881 : Int) * 15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 = (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881 : Int) * 15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 := rfl
  have hBridge19 : (q11EdgeS003G021082F00LogP5 * (q11EdgeS003G021082F00LogY ^ 2)) = q11EdgeS003G021082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00LogY ^ 2) 5 q11EdgeS003G021082F00LogP5 q11EdgeS003G021082F00LogP6 q11EdgeS003G021082F00LogP5_exact hBridge19
def q11EdgeS003G021082F00LogPositive : QI := ⟨((290216348221 : Rat) / 137438953472), ((1160865392885 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082F00LogPositive_exact : logPos q11EdgeS003G021082F00LogArgument q11EdgeS003G021082F00LogK = q11EdgeS003G021082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082F00LogArgument q11EdgeS003G021082F00LogK q11EdgeS003G021082F00LogDown q11EdgeS003G021082F00LogUp q11EdgeS003G021082F00LogY q11EdgeS003G021082F00LogH0 q11EdgeS003G021082F00LogP6 q11EdgeS003G021082F00LogPositive
    q11EdgeS003G021082F00LogDown_exact q11EdgeS003G021082F00LogUp_exact q11EdgeS003G021082F00LogY_exact q11EdgeS003G021082F00LogH0_exact q11EdgeS003G021082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00LogDown = N3.frac (1135447008389) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082F00LogUp = N3.frac (567723504195) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082F00LogY = N3.frac (35935380613) (2234958636165) := rfl
  have hBridge7 : q11EdgeS003G021082F00LogH0 = N3.frac (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996) (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125) := rfl
  have hBridge8 : q11EdgeS003G021082F00LogP6 = N3.frac (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881) (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1135447008389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135447008388 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2234958636165 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2234958636164 rfl
  have hInt15 : (0 : Int) * 2234958636165 ≤ (35935380613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35935380613 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G021082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35935380613 : Int) * (7256197799028379449844036043864154954920511161439871998215095412940969352396039262241050171572226893241591042628369695975996 : Int) * (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) = (260754229711297697118732978724349171572678425746856489369860310306144139379519794402323857268276926028631091478541972936572510771765548 : Int) * 2234958636165 * 7255572448789341197954599639077350379992459211343654351815778441723742629522342293531816784649022630871099170299359189453125 := rfl
  have hBridge21 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0) = N3.frac (260754229711297697118732978724349171572678425746856489369860310306144139379519794402323857268276926028631091478541972936572510771765548) (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (260754229711297697118732978724349171572678425746856489369860310306144139379519794402323857268276926028631091478541972936572510771765548 : Int) * (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) = (521508459422595394237465957448698343145356851493712978739720620612288278759039588804647714536553852057262182957083945873145021543531096 : Int) * 1 * 16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) = N3.frac (521508459422595394237465957448698343145356851493712978739720620612288278759039588804647714536553852057262182957083945873145021543531096) (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34713896720145916833514864115299325164542740616086397542796737815950782995457122295070289934303830971166532990220042184466518336831374384881957952457657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35935380613 : Int) * (4637319182912825062840690348478618340937764028633821688685526897477935348863394310372016864634920417931458873730281057267148881 : Int) * (34713896720145916833514864115299325164542740616086397542796737815950782995457122295070289934303830971166532990220042184466518336831374384881957952457657470703125 : Int) = (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * 2234958636165 * 15532232301046979423310504843926378539604832380911948206609344318021750261593447003690931476682071031185738361054121699142081239159421731875244140625 := rfl
  have hBridge31 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) = N3.frac (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053) (34713896720145916833514864115299325164542740616086397542796737815950782995457122295070289934303830971166532990220042184466518336831374384881957952457657470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2234958636165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (35935380613 : Int) * (35935380613 : Int) * (4995040105368516845907225 : Int) = (1291351579801176255769 : Int) * 2234958636165 * 2234958636165 := rfl
  have hBridge36 : (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) = N3.frac (1291351579801176255769) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G021082F00LogY ^ 2) = (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogY) := pow_two q11EdgeS003G021082F00LogY
  have hBridge38 : (q11EdgeS003G021082F00LogY ^ 2) = N3.frac (1291351579801176255769) (4995040105368516845907225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4995040105368516845907225 - (1291351579801176255769 : Int) * 1) * (4995040105368516845907225 : Int) = (4993748753788715669651456 : Int) * 1 * 4995040105368516845907225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2)) = N3.frac (4993748753788715669651456) (4995040105368516845907225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34713896720145916833514864115299325164542740616086397542796737815950782995457122295070289934303830971166532990220042184466518336831374384881957952457657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4995040105368516845907225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34704922248585130825239662203837632117242319287301857206269936912891852089475232104051584809675103264839909110040582316098943133462926721013369955942400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4993748753788715669651456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * 4995040105368516845907225 * (34704922248585130825239662203837632117242319287301857206269936912891852089475232104051584809675103264839909110040582316098943133462926721013369955942400000000000 : Int) = (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * 34713896720145916833514864115299325164542740616086397542796737815950782995457122295070289934303830971166532990220042184466518336831374384881957952457657470703125 * (4993748753788715669651456 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))) = N3.frac (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053) (34704922248585130825239662203837632117242319287301857206269936912891852089475232104051584809675103264839909110040582316098943133462926721013369955942400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34704922248585130825239662203837632117242319287301857206269936912891852089475232104051584809675103264839909110040582316098943133462926721013369955942400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * (17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 : Int) = (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * 1 * 34704922248585130825239662203837632117242319287301857206269936912891852089475232104051584809675103264839909110040582316098943133462926721013369955942400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2)))) = N3.frac (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053) (17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G021082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G021082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G021082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G021082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((567723504195 : Int) * 1099511627776 - (1135447008389 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G021082F00LogUp - q11EdgeS003G021082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1135447008389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1135447008389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1135447008389 : Int) = (1 : Int) * 1099511627776 * (1135447008389 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G021082F00LogUp - q11EdgeS003G021082F00LogDown) / q11EdgeS003G021082F00LogDown) = N3.frac (1) (1135447008389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (121467227870047957888338817713431712410348117505556500221944779195121482313163312364180546833862861426939681885142038106346300967120243523546794845798400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((521508459422595394237465957448698343145356851493712978739720620612288278759039588804647714536553852057262182957083945873145021543531096 : Int) * 17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 - (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * 16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625) * (121467227870047957888338817713431712410348117505556500221944779195121482313163312364180546833862861426939681885142038106346300967120243523546794845798400000000000 : Int) = (3906423328997788115697754252060941068053869355878680660895623924629556789160461043509026105164295256628554563397901628256759830226814006867002074925288222205293 : Int) * 16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 * 17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) = N3.frac (3906423328997788115697754252060941068053869355878680660895623924629556789160461043509026105164295256628554563397901628256759830226814006867002074925288222205293) (121467227870047957888338817713431712410348117505556500221944779195121482313163312364180546833862861426939681885142038106346300967120243523546794845798400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G021082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (121467227870047957888338817713431712410348117505556500221944779195121482313163312364180546833862861426939681885142038106346300967120243523546794845798400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3906423328997788115697754252060941068053869355878680660895623924629556789160461043509026105164295256628554563397901628256759830226814006867002074925288222205293 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 121467227870047957888338817713431712410348117505556500221944779195121482313163312364180546833862861426939681885142038106346300967120243523546794845798400000000000) * (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 : Int) = (2504789286276037568574589085342805229194372194192106002220934995798344024777613959666264011258352560787982451708066087935258015956592532263758092977019304134462018273541 : Int) * 121467227870047957888338817713431712410348117505556500221944779195121482313163312364180546833862861426939681885142038106346300967120243523546794845798400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogK : Rat) * L2.lo)) = N3.frac (2504789286276037568574589085342805229194372194192106002220934995798344024777613959666264011258352560787982451708066087935258015956592532263758092977019304134462018273541) (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((521508459422595394237465957448698343145356851493712978739720620612288278759039588804647714536553852057262182957083945873145021543531096 : Int) * 17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 + (166643829861938534632265850656254755573961149714136612787688804725318636530813011486317079655110764509332004773853956896359044660072044053 : Int) * 16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625) * (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 : Int) = (781284665799557623140017453135801641507744215557573645494731876145110940347897737355036113215145327757872600502614635791978095658729592452710220310105846164407 : Int) * 16215904304742575309169459296940916244209791141969005227261359277442704758976724997748167342053835127291892027566718888833616102197265625 * 17352461124292565412619831101918816058621159643650928603134968456445926044737616052025792404837551632419954555020291158049471566731463360506684977971200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) = N3.frac (781284665799557623140017453135801641507744215557573645494731876145110940347897737355036113215145327757872600502614635791978095658729592452710220310105846164407) (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1135447008389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((781284665799557623140017453135801641507744215557573645494731876145110940347897737355036113215145327757872600502614635791978095658729592452710220310105846164407 : Int) * 1135447008389 + (1 : Int) * 24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000) * (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 : Int) = (781284665820953113545578278577603855887990555585935230846743868361709648287570602364778529995591244648411547270413319431078159838615418729376460187225846164407 : Int) * 24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 * 1135447008389 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogUp - q11EdgeS003G021082F00LogDown) / q11EdgeS003G021082F00LogDown)) = N3.frac (781284665820953113545578278577603855887990555585935230846743868361709648287570602364778529995591244648411547270413319431078159838615418729376460187225846164407) (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G021082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((781284665820953113545578278577603855887990555585935230846743868361709648287570602364778529995591244648411547270413319431078159838615418729376460187225846164407 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000) * (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 : Int) = (2504789286277082270258129503550199976118699341410770949785086751361778213771200154059820954537191925081986795589469931228026082505632465868239725095302524243713799372539 : Int) * 24293445574009591577667763542686342482069623501111300044388955839024296462632662472836109366772572285387936377028407621269260193424048704709358969159680000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogUp - q11EdgeS003G021082F00LogDown) / q11EdgeS003G021082F00LogDown)) + ((q11EdgeS003G021082F00LogK : Rat) * L2.hi)) = N3.frac (2504789286277082270258129503550199976118699341410770949785086751361778213771200154059820954537191925081986795589469931228026082505632465868239725095302524243713799372539) (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2321730785768 : Int) * 1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 ≤ (2504789286276037568574589085342805229194372194192106002220934995798344024777613959666264011258352560787982451708066087935258015956592532263758092977019304134462018273541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704895967081750799282882569604200692023121032574653358332505000766942360118475602289724622452288107291285807410402941904169250817285077390700945969140489987322141474816 rfl
  have hInt114 : (2504789286276037568574589085342805229194372194192106002220934995798344024777613959666264011258352560787982451708066087935258015956592532263758092977019304134462018273541 : Int) * 1099511627776 < ((2321730785768 : Int)+1) * 1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481307430086686289470426197128530874484184802440546839147424483560415865596009870016726030222153898831172023499187273978118844564748550768935722446859510012677858525183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogK : Rat) * L2.lo))) = N3.frac (2321730785768) 1099511627776 := root129_rdn_cert (2321730785768 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2321730785770 : Int)-1) * 1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 < (2504789286277082270258129503550199976118699341410770949785086751361778213771200154059820954537191925081986795589469931228026082505632465868239725095302524243713799372539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667354218523166560429959953829980257456502703373636105092164681427963955824950001046846060703615279426033611354649306189073482925813748297850590463462883573843324043263 rfl
  have hInt118 : (2504789286277082270258129503550199976118699341410770949785086751361778213771200154059820954537191925081986795589469931228026082505632465868239725095302524243713799372539 : Int) * 1099511627776 ≤ (2321730785770 : Int) * 1186203397168437088753308766732731566507305835015200197479929484327358225714485472306450652674442006122457830909590215882288095382033628159636668416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518849178645270528323348812902751309050803131641564092387764802899394269889535471259604591970826726696424219554940909693214612456219879861786077952537116426156675956736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogUp - q11EdgeS003G021082F00LogDown) / q11EdgeS003G021082F00LogDown)) + ((q11EdgeS003G021082F00LogK : Rat) * L2.hi))) = N3.frac (2321730785770) 1099511627776 := root129_rup_cert (2321730785770 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G021082F00LogPositive.lo = N3.frac (290216348221) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G021082F00LogPositive.hi = N3.frac (1160865392885) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2321730785768 : Int) * 137438953472 = (290216348221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogK : Rat) * L2.lo))) = q11EdgeS003G021082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2321730785770 : Int) * 549755813888 = (1160865392885 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082F00LogY * q11EdgeS003G021082F00LogP6) / ((1 : Rat) - (q11EdgeS003G021082F00LogY ^ 2))))) + ((q11EdgeS003G021082F00LogUp - q11EdgeS003G021082F00LogDown) / q11EdgeS003G021082F00LogDown)) + ((q11EdgeS003G021082F00LogK : Rat) * L2.hi))) = q11EdgeS003G021082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G021082F00LogValue : QI := ⟨((290216348221 : Rat) / 137438953472), ((1160865392885 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082F00LogValue_exact : logI q11EdgeS003G021082F00LogArgument = q11EdgeS003G021082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082F00LogArgument q11EdgeS003G021082F00LogK q11EdgeS003G021082F00LogPositive q11EdgeS003G021082F00LogValue q11EdgeS003G021082F00LogK_exact q11EdgeS003G021082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00LogArgument = N3.frac (214771977702276769021949107741911928274025241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (214771977702276769021949107741911928274025241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214771977702276769021949107741911928274025240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F00LogPositive.lo = N3.frac (290216348221) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G021082F00LogPositive.hi = N3.frac (1160865392885) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082F00LogValue.lo = N3.frac (290216348221) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G021082F00LogValue.hi = N3.frac (1160865392885) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (290216348221 : Int) * 137438953472 = (290216348221 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G021082F00LogPositive.lo = q11EdgeS003G021082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1160865392885 : Int) * 549755813888 = (1160865392885 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082F00LogPositive.hi = q11EdgeS003G021082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082F00AtanMagnitude : Rat := ((14566528682005742444421 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082F00AtanReduced : Rat := ((1608794535850000000000 : Rat) / 14566528682005742444421)
def q11EdgeS003G021082F00AtanRatio : Rat := ((1608794535850000000000 : Rat) / 14566528682005742444421)
def q11EdgeS003G021082F00AtanDown : Rat := ((121435129637 : Rat) / 1099511627776)
def q11EdgeS003G021082F00AtanUp : Rat := ((60717564819 : Rat) / 549755813888)
def q11EdgeS003G021082F00AtanIndex : Nat := 0
theorem q11EdgeS003G021082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082F00AtanArgument = q11EdgeS003G021082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082F00AtanArgument = N3.frac (14566528682005742444421) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (14566528682005742444421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14566528682005742444421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082F00AtanMagnitude = N3.frac (14566528682005742444421) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14566528682005742444421 : Int) * 1608794535850000000000 = (14566528682005742444421 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082F00AtanArgument = q11EdgeS003G021082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082F00AtanMagnitude = q11EdgeS003G021082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G021082F00AtanMagnitude = N3.frac (14566528682005742444421) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (14566528682005742444421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12957734146155742444420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (14566528682005742444421 : Int) = (1608794535850000000000 : Int) * 1 * (14566528682005742444421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082F00AtanMagnitude) = N3.frac (1608794535850000000000) (14566528682005742444421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082F00AtanReduced = N3.frac (1608794535850000000000) (14566528682005742444421) := rfl
  have hInt14 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 14566528682005742444421 = (1608794535850000000000 : Int) * 14566528682005742444421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082F00AtanMagnitude) = q11EdgeS003G021082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082F00AtanIndex_exact : atIdx q11EdgeS003G021082F00AtanReduced = q11EdgeS003G021082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G021082F00AtanReduced = N3.frac (1608794535850000000000) (14566528682005742444421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14566528682005742444421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14566528682005742444420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1608794535850000000000 : Int) * 8 < (1 : Int) * 14566528682005742444421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1696172395205742444420 rfl
  have hBridge13 : q11EdgeS003G021082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G021082F00AtanIndex]
theorem q11EdgeS003G021082F00AtanRatio_exact : (q11EdgeS003G021082F00AtanReduced - (q11EdgeS003G021082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082F00AtanReduced * ((q11EdgeS003G021082F00AtanIndex : Rat) / 4)) = q11EdgeS003G021082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G021082F00AtanReduced = N3.frac (1608794535850000000000) (14566528682005742444421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G021082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G021082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G021082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 1 - (0 : Int) * 14566528682005742444421) * (14566528682005742444421 : Int) = (1608794535850000000000 : Int) * 14566528682005742444421 * 1 := rfl
  have hBridge16 : (q11EdgeS003G021082F00AtanReduced - ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1608794535850000000000) (14566528682005742444421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14566528682005742444421 * 1 := rfl
  have hBridge22 : (q11EdgeS003G021082F00AtanReduced * ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082F00AtanReduced * ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1608794535850000000000 : Int) * 1 * (14566528682005742444421 : Int) = (1608794535850000000000 : Int) * 14566528682005742444421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F00AtanReduced - ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F00AtanReduced * ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1608794535850000000000) (14566528682005742444421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082F00AtanRatio = N3.frac (1608794535850000000000) (14566528682005742444421) := rfl
  have hInt35 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14566528682005742444421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1608794535850000000000 : Int) * 14566528682005742444421 = (1608794535850000000000 : Int) * 14566528682005742444421 := rfl
  have hBridge38 : ((q11EdgeS003G021082F00AtanReduced - ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F00AtanReduced * ((q11EdgeS003G021082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082F00AtanDown_exact : rdn q11EdgeS003G021082F00AtanRatio = q11EdgeS003G021082F00AtanDown := by
  have hBridge1 : q11EdgeS003G021082F00AtanRatio = N3.frac (1608794535850000000000) (14566528682005742444421) := rfl
  have hInt2 : 0 < (14566528682005742444421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121435129637 : Int) * 14566528682005742444421 ≤ (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9121804852902597594823 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 < ((121435129637 : Int)+1) * 14566528682005742444421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5444723829103144849597 rfl
  have hBridge5 : (rdn q11EdgeS003G021082F00AtanRatio) = N3.frac (121435129637) 1099511627776 := root129_rdn_cert (121435129637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121435129637 : Int) * 1099511627776 = (121435129637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082F00AtanRatio) = q11EdgeS003G021082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082F00AtanUp_exact : rup q11EdgeS003G021082F00AtanRatio = q11EdgeS003G021082F00AtanUp := by
  have hBridge1 : q11EdgeS003G021082F00AtanRatio = N3.frac (1608794535850000000000) (14566528682005742444421) := rfl
  have hInt2 : 0 < (14566528682005742444421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121435129638 : Int)-1) * 14566528682005742444421 < (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9121804852902597594822 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 ≤ (121435129638 : Int) * 14566528682005742444421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5444723829103144849598 rfl
  have hBridge5 : (rup q11EdgeS003G021082F00AtanRatio) = N3.frac (121435129638) 1099511627776 := root129_rup_cert (121435129638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F00AtanUp = N3.frac (60717564819) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121435129638 : Int) * 549755813888 = (60717564819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082F00AtanRatio) = q11EdgeS003G021082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082F00AtanH0 : Rat := ((8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G021082F00AtanH1 : Rat := ((2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G021082F00AtanH2 : Rat := ((1213856969043287504914854005230409894038499311425971711347695784809261540013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G021082F00AtanH3 : Rat := ((143329651182685859534571313206917887211359563052879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G021082F00AtanH4 : Rat := ((13165465599371325960002015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F00AtanP1 : Rat := ((14746490709954995751769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082F00AtanP2 : Rat := ((217458988258788994643104074514338837466629361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082F00AtanP3 : Rat := ((3206756950154444407067113346006476243472038981189544159058683089609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082F00AtanP4 : Rat := ((47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082F00AtanP5 : Rat := ((697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082F00AtanP6 : Rat := ((10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082F00AtanH6_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 6 0 = q11EdgeS003G021082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082F00AtanH5_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 5 1 = q11EdgeS003G021082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14746490709954995751769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH6)) = q11EdgeS003G021082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F00AtanDown ^ 2) 5 0 q11EdgeS003G021082F00AtanH6 q11EdgeS003G021082F00AtanH5 q11EdgeS003G021082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6147494e4edeb4e5 : q11EdgeS003G021082F00AtanH4 = N3.frac (13165465599371325960002015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanH4_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 4 2 = q11EdgeS003G021082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH4 = N3.frac (13165465599371325960002015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6147494e4edeb4e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14746490709954995751769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14746490709954995751769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH5) = N3.frac (-14746490709954995751769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14746490709954995751769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165465599371325960002015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH5)) = N3.frac (13165465599371325960002015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165465599371325960002015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165465599371325960002015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH5)) = q11EdgeS003G021082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F00AtanDown ^ 2) 4 1 q11EdgeS003G021082F00AtanH5 q11EdgeS003G021082F00AtanH4 q11EdgeS003G021082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b53258bdb9f57971 : q11EdgeS003G021082F00AtanH3 = N3.frac (143329651182685859534571313206917887211359563052879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanH3_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 3 3 = q11EdgeS003G021082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH3 = N3.frac (143329651182685859534571313206917887211359563052879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b53258bdb9f57971
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F00AtanH4 = N3.frac (13165465599371325960002015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6147494e4edeb4e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14746490709954995751769 : Int) * (13165465599371325960002015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194144416153361338227640747427733104939679814535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH4) = N3.frac (-194144416153361338227640747427733104939679814535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194144416153361338227640747427733104939679814535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143329651182685859534571313206917887211359563052879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH4)) = N3.frac (143329651182685859534571313206917887211359563052879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143329651182685859534571313206917887211359563052879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143329651182685859534571313206917887211359563052879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH4)) = q11EdgeS003G021082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F00AtanDown ^ 2) 3 2 q11EdgeS003G021082F00AtanH4 q11EdgeS003G021082F00AtanH3 q11EdgeS003G021082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8294e6ff6ca05d84 : q11EdgeS003G021082F00AtanH2 = N3.frac (1213856969043287504914854005230409894038499311425971711347695784809261540013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanH2_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 2 4 = q11EdgeS003G021082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH2 = N3.frac (1213856969043287504914854005230409894038499311425971711347695784809261540013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8294e6ff6ca05d84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F00AtanH3 = N3.frac (143329651182685859534571313206917887211359563052879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b53258bdb9f57971
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14746490709954995751769 : Int) * (143329651182685859534571313206917887211359563052879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2113609369626567097274232556886527485989405821766445326115462537304792951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH3) = N3.frac (-2113609369626567097274232556886527485989405821766445326115462537304792951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2113609369626567097274232556886527485989405821766445326115462537304792951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213856969043287504914854005230409894038499311425971711347695784809261540013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH3)) = N3.frac (1213856969043287504914854005230409894038499311425971711347695784809261540013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213856969043287504914854005230409894038499311425971711347695784809261540013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213856969043287504914854005230409894038499311425971711347695784809261540013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH3)) = q11EdgeS003G021082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F00AtanDown ^ 2) 2 3 q11EdgeS003G021082F00AtanH3 q11EdgeS003G021082F00AtanH2 q11EdgeS003G021082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca594468c30ab789 : q11EdgeS003G021082F00AtanH1 = N3.frac (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanH1_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 1 5 = q11EdgeS003G021082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH1 = N3.frac (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca594468c30ab789
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F00AtanH2 = N3.frac (1213856969043287504914854005230409894038499311425971711347695784809261540013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8294e6ff6ca05d84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14746490709954995751769 : Int) * (1213856969043287504914854005230409894038499311425971711347695784809261540013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17900130517210968058734220535681042189760300539063301664029460465118058841112569413895453609032997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH2) = N3.frac (-17900130517210968058734220535681042189760300539063301664029460465118058841112569413895453609032997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17900130517210968058734220535681042189760300539063301664029460465118058841112569413895453609032997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH2)) = N3.frac (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH2)) = q11EdgeS003G021082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F00AtanDown ^ 2) 1 4 q11EdgeS003G021082F00AtanH2 q11EdgeS003G021082F00AtanH1 q11EdgeS003G021082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_101fb93a988fe918 : q11EdgeS003G021082F00AtanH0 = N3.frac (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanH0_exact : hsum (-q11EdgeS003G021082F00AtanDown ^ 2) 0 6 = q11EdgeS003G021082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge8 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (-14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F00AtanH0 = N3.frac (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_101fb93a988fe918
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F00AtanH1 = N3.frac (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca594468c30ab789
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14746490709954995751769 : Int) * (2449164895971440177107515850090151650176363422782870647624803596569545724435527265862625756802712283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36116587385590736172099787168915060724923688907058433017923060690946923502696085404157509667469665642157787429521795278627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH1) = N3.frac (-36116587385590736172099787168915060724923688907058433017923060690946923502696085404157509667469665642157787429521795278627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36116587385590736172099787168915060724923688907058433017923060690946923502696085404157509667469665642157787429521795278627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH1)) = N3.frac (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F00AtanDown ^ 2)) * q11EdgeS003G021082F00AtanH1)) = q11EdgeS003G021082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F00AtanDown ^ 2) 0 5 q11EdgeS003G021082F00AtanH1 q11EdgeS003G021082F00AtanH0 q11EdgeS003G021082F00AtanH1_exact hBridge33
theorem q11EdgeS003G021082F00AtanP0_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_17799a81fe7e9a92 : q11EdgeS003G021082F00AtanP1 = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanP1_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP1 = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17799a81fe7e9a92
  have hBridge2 : q11EdgeS003G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge10 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14746490709954995751769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00AtanP0 * (q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14746490709954995751769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14746490709954995751769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F00AtanP0 * (q11EdgeS003G021082F00AtanDown ^ 2)) = q11EdgeS003G021082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00AtanDown ^ 2) 0 q11EdgeS003G021082F00AtanP0 q11EdgeS003G021082F00AtanP1 q11EdgeS003G021082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab96ae2b5f6f2a9e : q11EdgeS003G021082F00AtanP2 = N3.frac (217458988258788994643104074514338837466629361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanP2_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP2 = N3.frac (217458988258788994643104074514338837466629361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab96ae2b5f6f2a9e
  have hBridge2 : q11EdgeS003G021082F00AtanP1 = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17799a81fe7e9a92
  have hBridge3 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge10 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14746490709954995751769 : Int) * (14746490709954995751769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (217458988258788994643104074514338837466629361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00AtanP1 * (q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (217458988258788994643104074514338837466629361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217458988258788994643104074514338837466629361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (217458988258788994643104074514338837466629361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F00AtanP1 * (q11EdgeS003G021082F00AtanDown ^ 2)) = q11EdgeS003G021082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00AtanDown ^ 2) 1 q11EdgeS003G021082F00AtanP1 q11EdgeS003G021082F00AtanP2 q11EdgeS003G021082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2e3e7a47fea83df : q11EdgeS003G021082F00AtanP3 = N3.frac (3206756950154444407067113346006476243472038981189544159058683089609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanP3_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP3 = N3.frac (3206756950154444407067113346006476243472038981189544159058683089609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2e3e7a47fea83df
  have hBridge2 : q11EdgeS003G021082F00AtanP2 = N3.frac (217458988258788994643104074514338837466629361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab96ae2b5f6f2a9e
  have hBridge3 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge10 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217458988258788994643104074514338837466629361 : Int) * (14746490709954995751769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3206756950154444407067113346006476243472038981189544159058683089609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00AtanP2 * (q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (3206756950154444407067113346006476243472038981189544159058683089609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3206756950154444407067113346006476243472038981189544159058683089609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3206756950154444407067113346006476243472038981189544159058683089609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F00AtanP2 * (q11EdgeS003G021082F00AtanDown ^ 2)) = q11EdgeS003G021082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00AtanDown ^ 2) 2 q11EdgeS003G021082F00AtanP2 q11EdgeS003G021082F00AtanP3 q11EdgeS003G021082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38bc969bb39dced2 : q11EdgeS003G021082F00AtanP4 = N3.frac (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanP4_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP4 = N3.frac (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38bc969bb39dced2
  have hBridge2 : q11EdgeS003G021082F00AtanP3 = N3.frac (3206756950154444407067113346006476243472038981189544159058683089609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2e3e7a47fea83df
  have hBridge3 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge10 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3206756950154444407067113346006476243472038981189544159058683089609 : Int) * (14746490709954995751769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00AtanP3 * (q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F00AtanP3 * (q11EdgeS003G021082F00AtanDown ^ 2)) = q11EdgeS003G021082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00AtanDown ^ 2) 3 q11EdgeS003G021082F00AtanP3 q11EdgeS003G021082F00AtanP4 q11EdgeS003G021082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a35d4018f3f3354 : q11EdgeS003G021082F00AtanP5 = N3.frac (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanP5_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP5 = N3.frac (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a35d4018f3f3354
  have hBridge2 : q11EdgeS003G021082F00AtanP4 = N3.frac (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38bc969bb39dced2
  have hBridge3 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge10 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47288411574536129828225410193517979544495832531474657655076469940757202911329274547268321 : Int) * (14746490709954995751769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00AtanP4 * (q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F00AtanP4 * (q11EdgeS003G021082F00AtanDown ^ 2)) = q11EdgeS003G021082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00AtanDown ^ 2) 4 q11EdgeS003G021082F00AtanP4 q11EdgeS003G021082F00AtanP5 q11EdgeS003G021082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_754bf2799f23c879 : q11EdgeS003G021082F00AtanP6 = N3.frac (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanP6_exact : (q11EdgeS003G021082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G021082F00AtanP6 = N3.frac (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_754bf2799f23c879
  have hBridge2 : q11EdgeS003G021082F00AtanP5 = N3.frac (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a35d4018f3f3354
  have hBridge3 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435129637 : Int) * (121435129637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746490709954995751769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F00AtanDown ^ 2) = (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanDown) := pow_two q11EdgeS003G021082F00AtanDown
  have hBridge10 : (q11EdgeS003G021082F00AtanDown ^ 2) = N3.frac (14746490709954995751769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697338121972425331658329789659184687820306945160524750954024057707375537267001053838409052949895496338753409849 : Int) * (14746490709954995751769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F00AtanP5 * (q11EdgeS003G021082F00AtanDown ^ 2)) = N3.frac (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F00AtanP5 * (q11EdgeS003G021082F00AtanDown ^ 2)) = q11EdgeS003G021082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F00AtanDown ^ 2) 5 q11EdgeS003G021082F00AtanP5 q11EdgeS003G021082F00AtanP6 q11EdgeS003G021082F00AtanP5_exact hBridge19
def q11EdgeS003G021082F00AtanSeries : QI := ⟨((17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Rat) / (45045 * 2 ^ 520)), ((17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G021082F00AtanShifted : QI := ⟨((17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Rat) / (45045 * 2 ^ 520)), ((17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G021082F00AtanPositive : QI := ⟨((4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G021082F00AtanValue : QI := ⟨((1606163869719 : Rat) / 1099511627776), ((1606163869721 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_600e97a199dbb801 : q11EdgeS003G021082F00AtanSeries.lo = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e52fb389d0162ca : q11EdgeS003G021082F00AtanSeries.hi = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanSeries_exact : atser q11EdgeS003G021082F00AtanRatio = q11EdgeS003G021082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082F00AtanRatio q11EdgeS003G021082F00AtanDown q11EdgeS003G021082F00AtanUp q11EdgeS003G021082F00AtanH0 q11EdgeS003G021082F00AtanP6 q11EdgeS003G021082F00AtanSeries
    q11EdgeS003G021082F00AtanDown_exact q11EdgeS003G021082F00AtanUp_exact q11EdgeS003G021082F00AtanH0_exact q11EdgeS003G021082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00AtanDown = N3.frac (121435129637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082F00AtanUp = N3.frac (60717564819) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082F00AtanH0 = N3.frac (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_101fb93a988fe918
  have hBridge7 : q11EdgeS003G021082F00AtanP6 = N3.frac (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_754bf2799f23c879
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121435129637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121435129637 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (121435129637 : Int) * (8911379240185547526985660143821521083827506883246201038940311609722397086785658653987563639448207920283246703456048269269213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1082154493276402523873328395404990477405122042513512246551480825431815439816207598279410717542180655946926225193438117510436363907965681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanH0) = N3.frac (1082154493276402523873328395404990477405122042513512246551480825431815439816207598279410717542180655946926225193438117510436363907965681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121435129637 : Int) * (10283290137363833851526042752362357088383722551578418362585961844064162906027681232549607833753649675849191451596362792668057923772881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) = N3.frac (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) / (13 : Rat)) = N3.frac (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1082154493276402523873328395404990477405122042513512246551480825431815439816207598279410717542180655946926225193438117510436363907965681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanH0) - ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) / (13 : Rat))) = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1082154493276402523873328395404990477405122042513512246551480825431815439816207598279410717542180655946926225193438117510436363907965681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1248752670925660701195394011914727121026763214851565652832047547090267201439358119185173571325385192708629591986236526325328967082384868379974197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17007178600544099217510474778040350617810451802267740617020647080711418086452704244937123222548163258279743899640515793625071746307195467111332557850774478288733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanH0) + ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) / (13 : Rat))) = N3.frac (17007178600544099217510474778040350617810451802267740617020647080711418086452704244937123222548163258279743899640515793625071746307195467111332557850774478288733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60717564819 : Int) * 1099511627776 - (121435129637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G021082F00AtanUp - q11EdgeS003G021082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17007178600544099217510474778040350617810451802267740617020647080711418086452704244937123222548163258279743899640515793625071746307195467111332557850774478288733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanH0) + ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F00AtanUp - q11EdgeS003G021082F00AtanDown)) = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082F00AtanSeries.lo = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_600e97a199dbb801
  have hBridge52 : q11EdgeS003G021082F00AtanSeries.hi = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e52fb389d0162ca
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanH0) - ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) / (13 : Rat))) = q11EdgeS003G021082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanH0) + ((q11EdgeS003G021082F00AtanDown * q11EdgeS003G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F00AtanUp - q11EdgeS003G021082F00AtanDown)) = q11EdgeS003G021082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2f949c145b2391bf : q11EdgeS003G021082F00AtanShifted.lo = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6814a9b1970e8e1 : q11EdgeS003G021082F00AtanShifted.hi = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanShifted_exact : atanS q11EdgeS003G021082F00AtanReduced = q11EdgeS003G021082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082F00AtanReduced q11EdgeS003G021082F00AtanRatio q11EdgeS003G021082F00AtanIndex q11EdgeS003G021082F00AtanSeries q11EdgeS003G021082F00AtanShifted
    q11EdgeS003G021082F00AtanIndex_exact q11EdgeS003G021082F00AtanRatio_exact q11EdgeS003G021082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00AtanSeries.lo = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_600e97a199dbb801
  have hBridge5 : q11EdgeS003G021082F00AtanSeries.hi = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e52fb389d0162ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G021082F00AtanSeries.lo) = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G021082F00AtanSeries.hi) = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G021082F00AtanShifted.lo = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f949c145b2391bf
  have hBridge17 : q11EdgeS003G021082F00AtanShifted.hi = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6814a9b1970e8e1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G021082F00AtanSeries.lo) = q11EdgeS003G021082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G021082F00AtanSeries.hi) = q11EdgeS003G021082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G021082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cedda333b4380e79 : q11EdgeS003G021082F00AtanPositive.lo = N3.frac (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b6ed89eef33f3a6 : q11EdgeS003G021082F00AtanPositive.hi = N3.frac (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F00AtanPositive_exact : atanP q11EdgeS003G021082F00AtanMagnitude = q11EdgeS003G021082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082F00AtanMagnitude q11EdgeS003G021082F00AtanReduced q11EdgeS003G021082F00AtanShifted q11EdgeS003G021082F00AtanPositive
    q11EdgeS003G021082F00AtanReduced_exact q11EdgeS003G021082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00AtanMagnitude = N3.frac (14566528682005742444421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (14566528682005742444421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12957734146155742444420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082F00AtanShifted.lo = N3.frac (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f949c145b2391bf
  have hBridge24 : q11EdgeS003G021082F00AtanShifted.hi = N3.frac (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6814a9b1970e8e1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17007178600684718380959458648102934665026484978510186220356990706201868811699029114912259564906482446692238895481410197737435507635520921175806098662396319266653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F00AtanShifted.hi) = N3.frac (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17007178600535445361500959949381066537307882743319025147941725730737291996951368693231148470782210005430458980255044990552607127179760937369451630712901257103523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F00AtanShifted.lo) = N3.frac (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082F00AtanPositive.lo = N3.frac (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cedda333b4380e79
  have hBridge46 : q11EdgeS003G021082F00AtanPositive.hi = N3.frac (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b6ed89eef33f3a6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F00AtanShifted.hi) = q11EdgeS003G021082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F00AtanShifted.lo) = q11EdgeS003G021082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082F00AtanValue_exact : atanI q11EdgeS003G021082F00AtanArgument = q11EdgeS003G021082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082F00AtanArgument q11EdgeS003G021082F00AtanMagnitude q11EdgeS003G021082F00AtanPositive q11EdgeS003G021082F00AtanValue
    q11EdgeS003G021082F00AtanMagnitude_exact q11EdgeS003G021082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00AtanArgument = N3.frac (14566528682005742444421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (14566528682005742444421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14566528682005742444421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F00AtanPositive.lo = N3.frac (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cedda333b4380e79
  have hBridge10 : q11EdgeS003G021082F00AtanPositive.hi = N3.frac (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b6ed89eef33f3a6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1606163869719 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1441299784610168324331735077674674016910623338030181864473165229881979129307210638953785149335660613118390241229214407111113757525786982513391579029421307840112748749737951232 rfl
  have hInt13 : (4307888407171959341191747605728587071584813774957745590272529634543014397410674058646105887169782416306165647497059590635405914128561391745761610973359777783114155424700686807 : Int) * 1099511627776 < ((1606163869719 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1507697814043465886363147520197310059321349481250015204372331963635827807873760667540552876840746442058843572501304460861090068896401168088352091475847530559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G021082F00AtanPositive.lo) = N3.frac (1606163869719) 1099511627776 := root129_rdn_cert (1606163869719 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1606163869721 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1622784315203114493872346842711967654331992998751003069395336777422910460084112170816282800011191302153159990104922609993445444364230991161421852938787612345878453218101428223 rfl
  have hInt17 : (4307888407174806498102292205742764897784288139027259187114246768221488152201229906538459766638025843266756613965114424205070090331761410093159603447402921107288530820684062249 : Int) * 1099511627776 ≤ (1606163869721 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1326213283450519716822535755160016421899979820529193999450160416094896477096859135678055226165215753024073823625596257978758382057957159440321817566481226054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G021082F00AtanPositive.hi) = N3.frac (1606163869721) 1099511627776 := root129_rup_cert (1606163869721 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082F00AtanValue.lo = N3.frac (1606163869719) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082F00AtanValue.hi = N3.frac (1606163869721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606163869719 : Int) * 1099511627776 = (1606163869719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082F00AtanPositive.lo) = q11EdgeS003G021082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606163869721 : Int) * 1099511627776 = (1606163869721 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082F00AtanPositive.hi) = q11EdgeS003G021082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082F00 : EV := ⟨⟨((682074325595 : Rat) / 1099511627776), ((21314822675 : Rat) / 34359738368)⟩, ⟨((290216348221 : Rat) / 274877906944), ((1160865392885 : Rat) / 1099511627776)⟩, ⟨((1606163869719 : Rat) / 1099511627776), ((1606163869721 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082F00AtU_exact : edge q11EdgeS003G021082F00U q11EdgeS003G021082Y = q11EdgeS003G021082F00 := by
  refine q11Edge082_exact q11EdgeS003G021082F00U q11EdgeS003G021082Y q11EdgeS003G021082F00LogArgument q11EdgeS003G021082F00AtanArgument q11EdgeS003G021082F00LogValue q11EdgeS003G021082F00AtanValue q11EdgeS003G021082F00
    q11EdgeS003G021082F00LogArgument_exact q11EdgeS003G021082F00AtanArgument_exact q11EdgeS003G021082F00LogValue_exact q11EdgeS003G021082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F00U = N3.frac (14566528682005742444421) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (14566528682005742444421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14566528682005742444421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082F00LogValue.lo = N3.frac (290216348221) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G021082F00LogValue.hi = N3.frac (1160865392885) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (290216348221 : Int) * (274877906944 : Int) = (290216348221 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) = N3.frac (290216348221) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1160865392885 : Int) * (1099511627776 : Int) = (1160865392885 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) = N3.frac (1160865392885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082F00AtanValue.lo = N3.frac (1606163869719) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082F00AtanValue.hi = N3.frac (1606163869721) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((290216348221 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15338441277 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) - (1 : Rat)) = N3.frac (15338441277) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14566528682005742444421 : Int) * (15338441277 : Int) * (1401522673197053856235525242880000 : Int) = (223427844798681287060537944765617 : Int) * 5098709782749406645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) - (1 : Rat))) = N3.frac (223427844798681287060537944765617) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1606163869719 : Int) * (8759516707481586601472032768 : Int) = (4037480714505653867072109375 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.lo) = N3.frac (4037480714505653867072109375) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((223427844798681287060537944765617 : Int) * 8759516707481586601472032768 + (4037480714505653867072109375 : Int) * 1401522673197053856235525242880000) * (1401522673197053856235525242880000 : Int) = (869424759119585905792075444765617 : Int) * 1401522673197053856235525242880000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.lo)) = N3.frac (869424759119585905792075444765617) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1160865392885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61353765109 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) - (1 : Rat)) = N3.frac (61353765109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14566528682005742444421 : Int) * (61353765109 : Int) * (5606090692788215424942100971520000 : Int) = (893711379209291676924157521506889 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) - (1 : Rat))) = N3.frac (893711379209291676924157521506889) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1606163869721 : Int) * (8759516707481586601472032768 : Int) = (4037480714510681349996640625 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.hi) = N3.frac (4037480714510681349996640625) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((893711379209291676924157521506889 : Int) * 8759516707481586601472032768 + (4037480714510681349996640625 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (3477699036496127740922007521506889 : Int) * 5606090692788215424942100971520000 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.hi)) = N3.frac (3477699036496127740922007521506889) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1401522673197053856235525242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (682074325595 : Int) * 1401522673197053856235525242880000 ≤ (869424759119585905792075444765617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350508387772293357668150953377792 rfl
  have hInt80 : (869424759119585905792075444765617 : Int) * 1099511627776 < ((682074325595 : Int)+1) * 1401522673197053856235525242880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51014285424760498567374289502207 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.lo))) = N3.frac (682074325595) 1099511627776 := root129_rdn_cert (682074325595 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((682074325600 : Int)-1) * 5606090692788215424942100971520000 < (3477699036496127740922007521506889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531515039873373262088146847268863 rfl
  have hInt84 : (3477699036496127740922007521506889 : Int) * 1099511627776 ≤ (682074325600 : Int) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3074575652914842162853954124251136 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.hi))) = N3.frac (682074325600) 1099511627776 := root129_rup_cert (682074325600 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082F00.g.lo = N3.frac (682074325595) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (682074325595 : Int) * 1099511627776 = (682074325595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.lo))) = q11EdgeS003G021082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082F00.g.hi = N3.frac (21314822675) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (682074325600 : Int) * 34359738368 = (21314822675 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F00AtanValue.hi))) = q11EdgeS003G021082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082F00.l.lo = N3.frac (290216348221) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (290216348221 : Int) * 274877906944 = (290216348221 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.lo) = q11EdgeS003G021082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082F00.l.hi = N3.frac (1160865392885) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1160865392885 : Int) * 1099511627776 = (1160865392885 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F00LogValue.hi) = q11EdgeS003G021082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082F00.a.lo = N3.frac (1606163869719) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1606163869719 : Int) * 1099511627776 = (1606163869719 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082F00AtanValue.lo = q11EdgeS003G021082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082F00.a.hi = N3.frac (1606163869721) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1606163869721 : Int) * 1099511627776 = (1606163869721 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082F00AtanValue.hi = q11EdgeS003G021082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082F00_exact : edge (q11EdgeS003G021082X + frequencyEdge 0) q11EdgeS003G021082Y = q11EdgeS003G021082F00 := by
  rw [q11EdgeS003G021082F00U_exact]
  exact q11EdgeS003G021082F00AtU_exact

end Li2Lean.P0.Q11Data
end
