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
def q11EdgeS003G021082F01U : Rat := ((19665238464755149089421 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082F01LogArgument : Rat := ((389309823734266270070465599525941365454115241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082F01AtanArgument : Rat := ((19665238464755149089421 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082F01U_exact : q11EdgeS003G021082X + frequencyEdge 1 = q11EdgeS003G021082F01U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 2 + (3 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (19665238464755149089421 : Int) * 5098709782749406645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G021082X + frequencyEdge 1) = N3.frac (19665238464755149089421) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082F01U = N3.frac (19665238464755149089421) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19665238464755149089421 : Int) * 5098709782749406645000 = (19665238464755149089421 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X + frequencyEdge 1) = q11EdgeS003G021082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082F01LogArgument_exact : q11EdgeS003G021082F01U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082F01LogArgument := by
  have hBridge1 : q11EdgeS003G021082F01U = N3.frac (19665238464755149089421) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19665238464755149089421 : Int) * (19665238464755149089421 : Int) * (25996841448704501507676213099570156025000000 : Int) = (386721603875685453135243099525941365454115241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082F01U * q11EdgeS003G021082F01U) = N3.frac (386721603875685453135243099525941365454115241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01U ^ 2) = (q11EdgeS003G021082F01U * q11EdgeS003G021082F01U) := pow_two q11EdgeS003G021082F01U
  have hBridge8 : (q11EdgeS003G021082F01U ^ 2) = N3.frac (386721603875685453135243099525941365454115241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((386721603875685453135243099525941365454115241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (389309823734266270070465599525941365454115241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082F01U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (389309823734266270070465599525941365454115241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082F01LogArgument = N3.frac (389309823734266270070465599525941365454115241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389309823734266270070465599525941365454115241 : Int) * 25996841448704501507676213099570156025000000 = (389309823734266270070465599525941365454115241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082F01U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082F01AtanArgument_exact : q11EdgeS003G021082F01U / q11EdgeS003G021082Y = q11EdgeS003G021082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G021082F01U = N3.frac (19665238464755149089421) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19665238464755149089421 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (19665238464755149089421 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082F01U / q11EdgeS003G021082Y) = N3.frac (19665238464755149089421) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082F01AtanArgument = N3.frac (19665238464755149089421) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19665238464755149089421 : Int) * 1608794535850000000000 = (19665238464755149089421 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082F01U / q11EdgeS003G021082Y) = q11EdgeS003G021082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082F01LogK : Int := 4
def q11EdgeS003G021082F01LogDown : Rat := ((64318312063 : Rat) / 68719476736)
def q11EdgeS003G021082F01LogUp : Rat := ((1029092993009 : Rat) / 1099511627776)
def q11EdgeS003G021082F01LogY : Rat := ((-4401164673 : Rat) / 133037788799)
theorem q11EdgeS003G021082F01LogK_exact : logRed q11EdgeS003G021082F01LogArgument = q11EdgeS003G021082F01LogK := by
  have hBridge1 : q11EdgeS003G021082F01LogArgument = N3.frac (389309823734266270070465599525941365454115241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12062189654228045490564718796205515083321639 : Int) * 389309823734266270070465599525941365454115241 + (180634595068118263398977260181049603878564967 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082F01LogArgument.num = (389309823734266270070465599525941365454115241 : Int) ∧ q11EdgeS003G021082F01LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (-12062189654228045490564718796205515083321639) (180634595068118263398977260181049603878564967) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 389309823734266270070465599525941365454115241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (389309823734266270070465599525941365454115241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 389309823734266270070465599525941365454115241 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (389309823734266270070465599525941365454115241 : Int) * 1 * (415949463179272024122819409593122496400000000 : Int) = (389309823734266270070465599525941365454115241 : Int) * 25996841448704501507676213099570156025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082F01LogArgument / pow2z (4 : Int)) = N3.frac (389309823734266270070465599525941365454115241) (415949463179272024122819409593122496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (415949463179272024122819409593122496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415949463179272024122819409593122496399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (389309823734266270070465599525941365454115241 : Int) * 3 ≤ (4 : Int) * 415949463179272024122819409593122496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495868381514289286279880839794665889237654277 rfl
  have hBridge42 : (q11EdgeS003G021082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (415949463179272024122819409593122496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415949463179272024122819409593122496399999999 rfl
  have hInt45 : (2 : Int) * 415949463179272024122819409593122496400000000 ≤ (389309823734266270070465599525941365454115241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336030544844254761965757979391579103562345723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G021082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 389309823734266270070465599525941365454115241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G021082F01LogDown_exact : rdn (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK) = q11EdgeS003G021082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogArgument = N3.frac (389309823734266270070465599525941365454115241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (415949463179272024122819409593122496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389309823734266270070465599525941365454115241 : Int) * 1 * (415949463179272024122819409593122496400000000 : Int) = (389309823734266270070465599525941365454115241 : Int) * 25996841448704501507676213099570156025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK) = N3.frac (389309823734266270070465599525941365454115241) (415949463179272024122819409593122496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (415949463179272024122819409593122496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1029092993008 : Int) * 415949463179272024122819409593122496400000000 ≤ (389309823734266270070465599525941365454115241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22806903035059547317627356533636898600534016 rfl
  have hInt18 : (389309823734266270070465599525941365454115241 : Int) * 1099511627776 < ((1029092993008 : Int)+1) * 415949463179272024122819409593122496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393142560144212476805192053059485597799465983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK)) = N3.frac (1029092993008) 1099511627776 := root129_rdn_cert (1029092993008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F01LogDown = N3.frac (64318312063) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1029092993008 : Int) * 68719476736 = (64318312063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK)) = q11EdgeS003G021082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F01LogUp_exact : rup (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK) = q11EdgeS003G021082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogArgument = N3.frac (389309823734266270070465599525941365454115241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (415949463179272024122819409593122496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389309823734266270070465599525941365454115241 : Int) * 1 * (415949463179272024122819409593122496400000000 : Int) = (389309823734266270070465599525941365454115241 : Int) * 25996841448704501507676213099570156025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK) = N3.frac (389309823734266270070465599525941365454115241) (415949463179272024122819409593122496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (415949463179272024122819409593122496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1029092993009 : Int)-1) * 415949463179272024122819409593122496400000000 < (389309823734266270070465599525941365454115241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22806903035059547317627356533636898600534015 rfl
  have hInt18 : (389309823734266270070465599525941365454115241 : Int) * 1099511627776 ≤ (1029092993009 : Int) * 415949463179272024122819409593122496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393142560144212476805192053059485597799465984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK)) = N3.frac (1029092993009) 1099511627776 := root129_rup_cert (1029092993009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F01LogUp = N3.frac (1029092993009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1029092993009 : Int) * 1099511627776 = (1029092993009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082F01LogArgument / pow2z q11EdgeS003G021082F01LogK)) = q11EdgeS003G021082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F01LogY_exact : logCoordinate q11EdgeS003G021082F01LogDown = q11EdgeS003G021082F01LogY := by
  have hBridge1 : q11EdgeS003G021082F01LogDown = N3.frac (64318312063) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((64318312063 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-4401164673 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082F01LogDown - (1 : Rat)) = N3.frac (-4401164673) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((64318312063 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (133037788799 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082F01LogDown + (1 : Rat)) = N3.frac (133037788799) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4401164673 : Int) * 68719476736 * (133037788799 : Int) = (-4401164673 : Int) * 68719476736 * (133037788799 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082F01LogDown - (1 : Rat)) / (q11EdgeS003G021082F01LogDown + (1 : Rat))) = N3.frac (-4401164673) (133037788799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082F01LogDown = ((q11EdgeS003G021082F01LogDown - (1 : Rat)) / (q11EdgeS003G021082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082F01LogDown = N3.frac (-4401164673) (133037788799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt23 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4401164673 : Int) * 133037788799 = (-4401164673 : Int) * 133037788799 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082F01LogDown = q11EdgeS003G021082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082F01LogH0 : Rat := ((668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572 : Rat) / 668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385)
def q11EdgeS003G021082F01LogH1 : Rat := ((37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809 : Rat) / 113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155)
def q11EdgeS003G021082F01LogH2 : Rat := ((427248444716070244974905720601588706026260352350326890717890063123552 : Rat) / 2134572141350918248357936393203991541287705273347601983755584723872385)
def q11EdgeS003G021082F01LogH3 : Rat := ((3448757115981270384907743511539972023090663735 : Rat) / 24120749413853848766169366980132041034698329677)
def q11EdgeS003G021082F01LogH4 : Rat := ((194863917988110397258772 : Rat) / 1752206271604205656377699)
def q11EdgeS003G021082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F01LogP1 : Rat := ((19370250478863196929 : Rat) / 17699053248527329862401)
def q11EdgeS003G021082F01LogP2 : Rat := ((375206603613899909937885873062235031041 : Rat) / 313256485894205828132069701040675857593484801)
def q11EdgeS003G021082F01LogP3 : Rat := ((7267845893324778445898529486964965100150080192268810873089 : Rat) / 5544343224288099346384250371958419587760273437266498659105414867201)
def q11EdgeS003G021082F01LogP4 : Rat := ((140779995395478208956473298288485213299199512121074992380013966674674233543681 : Rat) / 98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601)
def q11EdgeS003G021082F01LogP5 : Rat := ((2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649 : Rat) / 1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001)
def q11EdgeS003G021082F01LogP6 : Rat := ((52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921 : Rat) / 30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401)
theorem q11EdgeS003G021082F01LogH6_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 6 0 = q11EdgeS003G021082F01LogH6 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082F01LogH5_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 5 1 = q11EdgeS003G021082F01LogH5 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19370250478863196929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17699053248527329862401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH6)) = q11EdgeS003G021082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 5 0 q11EdgeS003G021082F01LogH6 q11EdgeS003G021082F01LogH5 q11EdgeS003G021082F01LogH6_exact hBridge32
theorem q11EdgeS003G021082F01LogH4_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 4 2 = q11EdgeS003G021082F01LogH4 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH4 = N3.frac (194863917988110397258772) (1752206271604205656377699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194689585733800628486411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19370250478863196929 : Int) * (1 : Int) * (194689585733800628486411 : Int) = (19370250478863196929 : Int) * 17699053248527329862401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH5) = N3.frac (19370250478863196929) (194689585733800628486411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194689585733800628486411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1752206271604205656377699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194689585733800628486411 + (19370250478863196929 : Int) * 9) * (1752206271604205656377699 : Int) = (194863917988110397258772 : Int) * 9 * 194689585733800628486411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH5)) = N3.frac (194863917988110397258772) (1752206271604205656377699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1752206271604205656377699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1752206271604205656377699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194863917988110397258772 : Int) * 1752206271604205656377699 = (194863917988110397258772 : Int) * 1752206271604205656377699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH5)) = q11EdgeS003G021082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 4 1 q11EdgeS003G021082F01LogH5 q11EdgeS003G021082F01LogH4 q11EdgeS003G021082F01LogH5_exact hBridge32
theorem q11EdgeS003G021082F01LogH3_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 3 3 = q11EdgeS003G021082F01LogH3 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH3 = N3.frac (3448757115981270384907743511539972023090663735) (24120749413853848766169366980132041034698329677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F01LogH4 = N3.frac (194863917988110397258772) (1752206271604205656377699) := rfl
  have hInt19 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1752206271604205656377699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3445821344836264109452766711447434433528332811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19370250478863196929 : Int) * (194863917988110397258772 : Int) * (3445821344836264109452766711447434433528332811 : Int) = (419395877858039350710971441791084223190132 : Int) * 17699053248527329862401 * 1752206271604205656377699 := rfl
  have hBridge23 : ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH4) = N3.frac (419395877858039350710971441791084223190132) (3445821344836264109452766711447434433528332811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3445821344836264109452766711447434433528332811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24120749413853848766169366980132041034698329677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3445821344836264109452766711447434433528332811 + (419395877858039350710971441791084223190132 : Int) * 7) * (24120749413853848766169366980132041034698329677 : Int) = (3448757115981270384907743511539972023090663735 : Int) * 7 * 3445821344836264109452766711447434433528332811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH4)) = N3.frac (3448757115981270384907743511539972023090663735) (24120749413853848766169366980132041034698329677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24120749413853848766169366980132041034698329677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24120749413853848766169366980132041034698329677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3448757115981270384907743511539972023090663735 : Int) * 24120749413853848766169366980132041034698329677 = (3448757115981270384907743511539972023090663735 : Int) * 24120749413853848766169366980132041034698329677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH4)) = q11EdgeS003G021082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 3 2 q11EdgeS003G021082F01LogH4 q11EdgeS003G021082F01LogH3 q11EdgeS003G021082F01LogH4_exact hBridge32
theorem q11EdgeS003G021082F01LogH2_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 2 4 = q11EdgeS003G021082F01LogH2 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH2 = N3.frac (427248444716070244974905720601588706026260352350326890717890063123552) (2134572141350918248357936393203991541287705273347601983755584723872385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F01LogH3 = N3.frac (3448757115981270384907743511539972023090663735) (24120749413853848766169366980132041034698329677) := rfl
  have hInt19 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24120749413853848766169366980132041034698329677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (426914428270183649671587278640798308257541054669520396751116944774477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19370250478863196929 : Int) * (3448757115981270384907743511539972023090663735 : Int) * (426914428270183649671587278640798308257541054669520396751116944774477 : Int) = (66803289177319060663688392158079553743859536161298793354623669815 : Int) * 17699053248527329862401 * 24120749413853848766169366980132041034698329677 := rfl
  have hBridge23 : ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH3) = N3.frac (66803289177319060663688392158079553743859536161298793354623669815) (426914428270183649671587278640798308257541054669520396751116944774477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426914428270183649671587278640798308257541054669520396751116944774477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2134572141350918248357936393203991541287705273347601983755584723872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 426914428270183649671587278640798308257541054669520396751116944774477 + (66803289177319060663688392158079553743859536161298793354623669815 : Int) * 5) * (2134572141350918248357936393203991541287705273347601983755584723872385 : Int) = (427248444716070244974905720601588706026260352350326890717890063123552 : Int) * 5 * 426914428270183649671587278640798308257541054669520396751116944774477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH3)) = N3.frac (427248444716070244974905720601588706026260352350326890717890063123552) (2134572141350918248357936393203991541287705273347601983755584723872385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2134572141350918248357936393203991541287705273347601983755584723872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2134572141350918248357936393203991541287705273347601983755584723872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (427248444716070244974905720601588706026260352350326890717890063123552 : Int) * 2134572141350918248357936393203991541287705273347601983755584723872385 = (427248444716070244974905720601588706026260352350326890717890063123552 : Int) * 2134572141350918248357936393203991541287705273347601983755584723872385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH3)) = q11EdgeS003G021082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 2 3 q11EdgeS003G021082F01LogH3 q11EdgeS003G021082F01LogH2 q11EdgeS003G021082F01LogH3_exact hBridge32
theorem q11EdgeS003G021082F01LogH1_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 1 5 = q11EdgeS003G021082F01LogH1 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH1 = N3.frac (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809) (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F01LogH2 = N3.frac (427248444716070244974905720601588706026260352350326890717890063123552) (2134572141350918248357936393203991541287705273347601983755584723872385) := rfl
  have hInt19 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2134572141350918248357936393203991541287705273347601983755584723872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37779905992592908364965592428876102157817257211700816255747958091929866001411402361933696385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19370250478863196929 : Int) * (427248444716070244974905720601588706026260352350326890717890063123552 : Int) * (37779905992592908364965592428876102157817257211700816255747958091929866001411402361933696385 : Int) = (8275909390855015782405682744898474380552394474229319607887723862584234608905722233971808 : Int) * 17699053248527329862401 * 2134572141350918248357936393203991541287705273347601983755584723872385 := rfl
  have hBridge23 : ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH2) = N3.frac (8275909390855015782405682744898474380552394474229319607887723862584234608905722233971808) (37779905992592908364965592428876102157817257211700816255747958091929866001411402361933696385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37779905992592908364965592428876102157817257211700816255747958091929866001411402361933696385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37779905992592908364965592428876102157817257211700816255747958091929866001411402361933696385 + (8275909390855015782405682744898474380552394474229319607887723862584234608905722233971808 : Int) * 3) * (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 : Int) = (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809 : Int) * 3 * 37779905992592908364965592428876102157817257211700816255747958091929866001411402361933696385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH2)) = N3.frac (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809) (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809 : Int) * 113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 = (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809 : Int) * 113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH2)) = q11EdgeS003G021082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 1 4 q11EdgeS003G021082F01LogH2 q11EdgeS003G021082F01LogH1 q11EdgeS003G021082F01LogH2_exact hBridge32
theorem q11EdgeS003G021082F01LogH0_exact : hsum (q11EdgeS003G021082F01LogY ^ 2) 0 6 = q11EdgeS003G021082F01LogH0 := by
  have hBridge1 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt2 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge6 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge8 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F01LogH0 = N3.frac (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572) (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F01LogH1 = N3.frac (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809) (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155) := rfl
  have hInt19 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19370250478863196929 : Int) * (37804733720765473412312809477110797580958914395123504214571621263517618705238119528635611809 : Int) * (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) = (244095720485984353313391996346089308276511597175042167387461820919541299403926644702376531773985960791854978187 : Int) * 17699053248527329862401 * 113339717977778725094896777286628306473451771635102448767243874275789598004234207085801089155 := rfl
  have hBridge23 : ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH1) = N3.frac (244095720485984353313391996346089308276511597175042167387461820919541299403926644702376531773985960791854978187) (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 + (244095720485984353313391996346089308276511597175042167387461820919541299403926644702376531773985960791854978187 : Int) * 1) * (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) = (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572 : Int) * 1 * 668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH1)) = N3.frac (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572) (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572 : Int) * 668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 = (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572 : Int) * 668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F01LogY ^ 2) * q11EdgeS003G021082F01LogH1)) = q11EdgeS003G021082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 0 5 q11EdgeS003G021082F01LogH1 q11EdgeS003G021082F01LogH0 q11EdgeS003G021082F01LogH1_exact hBridge32
theorem q11EdgeS003G021082F01LogP0_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F01LogP0 := by
  have hBridge1 : q11EdgeS003G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082F01LogP1_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F01LogP1 := by
  have hBridge1 : q11EdgeS003G021082F01LogP1 = N3.frac (19370250478863196929) (17699053248527329862401) := rfl
  have hBridge2 : q11EdgeS003G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt4 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge8 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge10 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19370250478863196929 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 1 * 17699053248527329862401 := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogP0 * (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19370250478863196929 : Int) * 17699053248527329862401 = (19370250478863196929 : Int) * 17699053248527329862401 := rfl
  have hBridge19 : (q11EdgeS003G021082F01LogP0 * (q11EdgeS003G021082F01LogY ^ 2)) = q11EdgeS003G021082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 0 q11EdgeS003G021082F01LogP0 q11EdgeS003G021082F01LogP1 q11EdgeS003G021082F01LogP0_exact hBridge19
theorem q11EdgeS003G021082F01LogP2_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F01LogP2 := by
  have hBridge1 : q11EdgeS003G021082F01LogP2 = N3.frac (375206603613899909937885873062235031041) (313256485894205828132069701040675857593484801) := rfl
  have hBridge2 : q11EdgeS003G021082F01LogP1 = N3.frac (19370250478863196929) (17699053248527329862401) := rfl
  have hBridge3 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt4 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge8 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge10 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge9.trans hBridge8
  have hInt11 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (313256485894205828132069701040675857593484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19370250478863196929 : Int) * (19370250478863196929 : Int) * (313256485894205828132069701040675857593484801 : Int) = (375206603613899909937885873062235031041 : Int) * 17699053248527329862401 * 17699053248527329862401 := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogP1 * (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (375206603613899909937885873062235031041) (313256485894205828132069701040675857593484801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313256485894205828132069701040675857593484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (313256485894205828132069701040675857593484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375206603613899909937885873062235031041 : Int) * 313256485894205828132069701040675857593484801 = (375206603613899909937885873062235031041 : Int) * 313256485894205828132069701040675857593484801 := rfl
  have hBridge19 : (q11EdgeS003G021082F01LogP1 * (q11EdgeS003G021082F01LogY ^ 2)) = q11EdgeS003G021082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 1 q11EdgeS003G021082F01LogP1 q11EdgeS003G021082F01LogP2 q11EdgeS003G021082F01LogP1_exact hBridge19
theorem q11EdgeS003G021082F01LogP3_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F01LogP3 := by
  have hBridge1 : q11EdgeS003G021082F01LogP3 = N3.frac (7267845893324778445898529486964965100150080192268810873089) (5544343224288099346384250371958419587760273437266498659105414867201) := rfl
  have hBridge2 : q11EdgeS003G021082F01LogP2 = N3.frac (375206603613899909937885873062235031041) (313256485894205828132069701040675857593484801) := rfl
  have hBridge3 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt4 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge8 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge10 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge9.trans hBridge8
  have hInt11 : (313256485894205828132069701040675857593484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5544343224288099346384250371958419587760273437266498659105414867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375206603613899909937885873062235031041 : Int) * (19370250478863196929 : Int) * (5544343224288099346384250371958419587760273437266498659105414867201 : Int) = (7267845893324778445898529486964965100150080192268810873089 : Int) * 313256485894205828132069701040675857593484801 * 17699053248527329862401 := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogP2 * (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (7267845893324778445898529486964965100150080192268810873089) (5544343224288099346384250371958419587760273437266498659105414867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5544343224288099346384250371958419587760273437266498659105414867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5544343224288099346384250371958419587760273437266498659105414867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7267845893324778445898529486964965100150080192268810873089 : Int) * 5544343224288099346384250371958419587760273437266498659105414867201 = (7267845893324778445898529486964965100150080192268810873089 : Int) * 5544343224288099346384250371958419587760273437266498659105414867201 := rfl
  have hBridge19 : (q11EdgeS003G021082F01LogP2 * (q11EdgeS003G021082F01LogY ^ 2)) = q11EdgeS003G021082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 2 q11EdgeS003G021082F01LogP2 q11EdgeS003G021082F01LogP3 q11EdgeS003G021082F01LogP2_exact hBridge19
theorem q11EdgeS003G021082F01LogP4_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F01LogP4 := by
  have hBridge1 : q11EdgeS003G021082F01LogP4 = N3.frac (140779995395478208956473298288485213299199512121074992380013966674674233543681) (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601) := rfl
  have hBridge2 : q11EdgeS003G021082F01LogP3 = N3.frac (7267845893324778445898529486964965100150080192268810873089) (5544343224288099346384250371958419587760273437266498659105414867201) := rfl
  have hBridge3 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt4 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge8 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge10 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge9.trans hBridge8
  have hInt11 : (5544343224288099346384250371958419587760273437266498659105414867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7267845893324778445898529486964965100150080192268810873089 : Int) * (19370250478863196929 : Int) * (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 : Int) = (140779995395478208956473298288485213299199512121074992380013966674674233543681 : Int) * 5544343224288099346384250371958419587760273437266498659105414867201 * 17699053248527329862401 := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogP3 * (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (140779995395478208956473298288485213299199512121074992380013966674674233543681) (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140779995395478208956473298288485213299199512121074992380013966674674233543681 : Int) * 98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 = (140779995395478208956473298288485213299199512121074992380013966674674233543681 : Int) * 98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 := rfl
  have hBridge19 : (q11EdgeS003G021082F01LogP3 * (q11EdgeS003G021082F01LogY ^ 2)) = q11EdgeS003G021082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 3 q11EdgeS003G021082F01LogP3 q11EdgeS003G021082F01LogP4 q11EdgeS003G021082F01LogP3_exact hBridge19
theorem q11EdgeS003G021082F01LogP5_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F01LogP5 := by
  have hBridge1 : q11EdgeS003G021082F01LogP5 = N3.frac (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649) (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001) := rfl
  have hBridge2 : q11EdgeS003G021082F01LogP4 = N3.frac (140779995395478208956473298288485213299199512121074992380013966674674233543681) (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601) := rfl
  have hBridge3 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt4 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge8 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge10 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge9.trans hBridge8
  have hInt11 : (98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140779995395478208956473298288485213299199512121074992380013966674674233543681 : Int) * (19370250478863196929 : Int) * (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 : Int) = (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649 : Int) * 98129625954786774973936603711366499111213655095326795469475215823194457146523123018009601 * 17699053248527329862401 := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogP4 * (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649) (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649 : Int) * 1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 = (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649 : Int) * 1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 := rfl
  have hBridge19 : (q11EdgeS003G021082F01LogP4 * (q11EdgeS003G021082F01LogY ^ 2)) = q11EdgeS003G021082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 4 q11EdgeS003G021082F01LogP4 q11EdgeS003G021082F01LogP5 q11EdgeS003G021082F01LogP4_exact hBridge19
theorem q11EdgeS003G021082F01LogP6_exact : (q11EdgeS003G021082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F01LogP6 := by
  have hBridge1 : q11EdgeS003G021082F01LogP6 = N3.frac (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921) (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401) := rfl
  have hBridge2 : q11EdgeS003G021082F01LogP5 = N3.frac (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649) (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001) := rfl
  have hBridge3 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hInt4 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge8 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge10 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge9.trans hBridge8
  have hInt11 : (1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2726943773223620435767721717824415330557872698862398642044022105227911099804457664599852226555649 : Int) * (19370250478863196929 : Int) * (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 : Int) = (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921 : Int) * 1736801475031840652902097069558050630209127317332892854512977955064057486250491803390348320630885846740226912001 * 17699053248527329862401 := rfl
  have hBridge15 : (q11EdgeS003G021082F01LogP5 * (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921) (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921 : Int) * 30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 = (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921 : Int) * 30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 := rfl
  have hBridge19 : (q11EdgeS003G021082F01LogP5 * (q11EdgeS003G021082F01LogY ^ 2)) = q11EdgeS003G021082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01LogY ^ 2) 5 q11EdgeS003G021082F01LogP5 q11EdgeS003G021082F01LogP6 q11EdgeS003G021082F01LogP5_exact hBridge19
def q11EdgeS003G021082F01LogPositive : QI := ⟨((2975718754025 : Rat) / 1099511627776), ((2975718754027 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082F01LogPositive_exact : logPos q11EdgeS003G021082F01LogArgument q11EdgeS003G021082F01LogK = q11EdgeS003G021082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082F01LogArgument q11EdgeS003G021082F01LogK q11EdgeS003G021082F01LogDown q11EdgeS003G021082F01LogUp q11EdgeS003G021082F01LogY q11EdgeS003G021082F01LogH0 q11EdgeS003G021082F01LogP6 q11EdgeS003G021082F01LogPositive
    q11EdgeS003G021082F01LogDown_exact q11EdgeS003G021082F01LogUp_exact q11EdgeS003G021082F01LogY_exact q11EdgeS003G021082F01LogH0_exact q11EdgeS003G021082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01LogDown = N3.frac (64318312063) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G021082F01LogUp = N3.frac (1029092993009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082F01LogY = N3.frac (-4401164673) (133037788799) := rfl
  have hBridge7 : q11EdgeS003G021082F01LogH0 = N3.frac (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572) (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385) := rfl
  have hBridge8 : q11EdgeS003G021082F01LogP6 = N3.frac (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921) (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (64318312063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64318312062 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (133037788799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133037788798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4401164673 : Int) * 1 < (0 : Int) * 133037788799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4401164672 rfl
  have hBridge16 : q11EdgeS003G021082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082F01LogY) = N3.frac (4401164673) (133037788799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4401164673) (133037788799))
  have hInt18 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4401164673 : Int) * (668912663607744635720620763776195581938790528770338791154883974520581673505843270949986479974665036955779216098572 : Int) * (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) = (-2943994784392738419938850003162070073567681723571005217872400220073816172845137463179847645492117695658014949080667972146956 : Int) * 133037788799 * 668668567887258651367307371779849492630514017173163748987496512699662132206439344305284103442891050994987361120385 := rfl
  have hBridge22 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0) = N3.frac (-2943994784392738419938850003162070073567681723571005217872400220073816172845137463179847645492117695658014949080667972146956) (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2943994784392738419938850003162070073567681723571005217872400220073816172845137463179847645492117695658014949080667972146956 : Int) * (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) = (-5887989568785476839877700006324140147135363447142010435744800440147632345690274926359695290984235391316029898161335944293912 : Int) * 1 * 88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) = N3.frac (-5887989568785476839877700006324140147135363447142010435744800440147632345690274926359695290984235391316029898161335944293912) (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4089547275822109985083315937452495623591595899257507767342282076262487646995603715513315946928050500618127090069058055708935938804999026458934399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4401164673 : Int) * (52821583929117846837422581492075701320961801526360602922710734382219681443969649490682271626762028791666870464401921 : Int) * (4089547275822109985083315937452495623591595899257507767342282076262487646995603715513315946928050500618127090069058055708935938804999026458934399 : Int) = (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * 133037788799 * 30739741788709357494011696133561318780165693929796234416007358585010509476993158089758547648213836280074589802180571461145004465574401 := rfl
  have hBridge32 : ((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) = N3.frac (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833) (4089547275822109985083315937452495623591595899257507767342282076262487646995603715513315946928050500618127090069058055708935938804999026458934399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (133037788799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4401164673 : Int) * (-4401164673 : Int) * (17699053248527329862401 : Int) = (19370250478863196929 : Int) * 133037788799 * 133037788799 := rfl
  have hBridge37 : (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) = N3.frac (19370250478863196929) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082F01LogY ^ 2) = (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogY) := pow_two q11EdgeS003G021082F01LogY
  have hBridge39 : (q11EdgeS003G021082F01LogY ^ 2) = N3.frac (19370250478863196929) (17699053248527329862401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17699053248527329862401 - (19370250478863196929 : Int) * 1) * (17699053248527329862401 : Int) = (17679682998048466665472 : Int) * 1 * 17699053248527329862401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2)) = N3.frac (17679682998048466665472) (17699053248527329862401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4089547275822109985083315937452495623591595899257507767342282076262487646995603715513315946928050500618127090069058055708935938804999026458934399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17699053248527329862401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4085071581333512515608535270525882652211068871245541942416735910957070115503159437612054066945528175331897669168687222647584689098820195742384128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17679682998048466665472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * 17699053248527329862401 * (4085071581333512515608535270525882652211068871245541942416735910957070115503159437612054066945528175331897669168687222647584689098820195742384128 : Int) = (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * 4089547275822109985083315937452495623591595899257507767342282076262487646995603715513315946928050500618127090069058055708935938804999026458934399 * (17679682998048466665472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))) = N3.frac (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833) (4085071581333512515608535270525882652211068871245541942416735910957070115503159437612054066945528175331897669168687222647584689098820195742384128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4085071581333512515608535270525882652211068871245541942416735910957070115503159437612054066945528175331897669168687222647584689098820195742384128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * (2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 : Int) = (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * 1 * 4085071581333512515608535270525882652211068871245541942416735910957070115503159437612054066945528175331897669168687222647584689098820195742384128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2)))) = N3.frac (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833) (2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G021082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G021082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1029092993009 : Int) * 68719476736 - (64318312063 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G021082F01LogUp - q11EdgeS003G021082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1029092993008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (64318312063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1029092993008 : Int) = (1 : Int) * 1099511627776 * (64318312063 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082F01LogUp - q11EdgeS003G021082F01LogDown) / q11EdgeS003G021082F01LogDown) = N3.frac (1) (1029092993008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5887989568785476839877700006324140147135363447142010435744800440147632345690274926359695290984235391316029898161335944293912 : Int) * 2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 - (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * 88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615) * (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) = (-52048894535971658897524194547126005984494074376572338402608702566622363272405410843300332441284564295840492407031313555944189622073682059811783937 : Int) * 88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 * 2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) = N3.frac (-52048894535971658897524194547126005984494074376572338402608702566622363272405410843300332441284564295840492407031313555944189622073682059811783937) (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52048894535971658897524194547126005984494074376572338402608702566622363272405410843300332441284564295840492407031313555944189622073682059811783937 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640) * (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 : Int) = (202965651434319219973098831922228271023196133431239127627125758396663561632247155911062070408040930401176408398266734449653062800886995766857433265001693388190927 : Int) * 786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogK : Rat) * L2.lo)) = N3.frac (202965651434319219973098831922228271023196133431239127627125758396663561632247155911062070408040930401176408398266734449653062800886995766857433265001693388190927) (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5887989568785476839877700006324140147135363447142010435744800440147632345690274926359695290984235391316029898161335944293912 : Int) * 2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 + (232476489160738003554689040035387206095516515260255763842415033560911741296512850222583256551095282495693107072392838778536833 : Int) * 88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615) * (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) = (-52048894535971658718517297893357743247383513549324189709060985816225425113745835001398291642969669624451384862687946034260497176331196200338422527 : Int) * 88958187711114910103689410700163389524585630759492417848441611148286672063138293355490429933527408400238267356408123643567615 * 2042535790666756257804267635262941326105534435622770971208367955478535057751579718806027033472764087665948834584343611323792344549410097871192064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) = N3.frac (-52048894535971658718517297893357743247383513549324189709060985816225425113745835001398291642969669624451384862687946034260497176331196200338422527) (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1029092993008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52048894535971658718517297893357743247383513549324189709060985816225425113745835001398291642969669624451384862687946034260497176331196200338422527 : Int) * 1029092993008 + (1 : Int) * 786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640) * (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) = (-52048894535207513704655962624171091271586085109594981164933882663787378304850954475510580008795498627240425516690627960453542642175501665958984447 : Int) * 786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 * 1029092993008 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogUp - q11EdgeS003G021082F01LogDown) / q11EdgeS003G021082F01LogDown)) = N3.frac (-52048894535207513704655962624171091271586085109594981164933882663787378304850954475510580008795498627240425516690627960453542642175501665958984447) (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52048894535207513704655962624171091271586085109594981164933882663787378304850954475510580008795498627240425516690627960453542642175501665958984447 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640) * (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 : Int) = (202965651434392094537843183980694392634784283591578701189736131219777389553467491205711833174061371307277763809976399966553717420595826557881778634398484040534833 : Int) * 786376279406701159254643039576232410550630757714766823915221662859235997234358191740320407887014173751390301314972290359660052651522887680408944640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogUp - q11EdgeS003G021082F01LogDown) / q11EdgeS003G021082F01LogDown)) + ((q11EdgeS003G021082F01LogK : Rat) * L2.hi)) = N3.frac (202965651434392094537843183980694392634784283591578701189736131219777389553467491205711833174061371307277763809976399966553717420595826557881778634398484040534833) (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2975718754025 : Int) * 74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 ≤ (202965651434319219973098831922228271023196133431239127627125758396663561632247155911062070408040930401176408398266734449653062800886995766857433265001693388190927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68435790065458066348981368794323198491226267540694444373958633807855924622682619322228944589759906752031764265994820496096247398010347029702268646262801644388352 rfl
  have hInt115 : (202965651434319219973098831922228271023196133431239127627125758396663561632247155911062070408040930401176408398266734449653062800886995766857433265001693388190927 : Int) * 1099511627776 < ((2975718754025 : Int)+1) * 74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6558896004669531388773742859599112390448571261144127547887914545266404825479287086111548410939534561844416508214420451594721368347350235961731353737198355611647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogK : Rat) * L2.lo))) = N3.frac (2975718754025) 1099511627776 := root129_rdn_cert (2975718754025 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2975718754027 : Int)-1) * 74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 < (202965651434392094537843183980694392634784283591578701189736131219777389553467491205711833174061371307277763809976399966553717420595826557881778634398484040534833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73567535300860501717727952047260294917231353474282346856229540050062747347385955593259653945778124206956567091720778944436072832580317314311574035211797458321407 rfl
  have hInt119 : (202965651434392094537843183980694392634784283591578701189736131219777389553467491205711833174061371307277763809976399966553717420595826557881778634398484040534833 : Int) * 1099511627776 ≤ (2975718754027 : Int) * 74994686070127597737755111653922310881674838801838571921846548353122329448161906408340493000699441313876180774209240947690968766357697265664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427150769267096020027159606662015964443485327556225065617008303059582100775950815080839054921317106919613682488462003254895933777379951352425964788202541678592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogUp - q11EdgeS003G021082F01LogDown) / q11EdgeS003G021082F01LogDown)) + ((q11EdgeS003G021082F01LogK : Rat) * L2.hi))) = N3.frac (2975718754027) 1099511627776 := root129_rup_cert (2975718754027 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082F01LogPositive.lo = N3.frac (2975718754025) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G021082F01LogPositive.hi = N3.frac (2975718754027) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2975718754025 : Int) * 1099511627776 = (2975718754025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogK : Rat) * L2.lo))) = q11EdgeS003G021082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2975718754027 : Int) * 1099511627776 = (2975718754027 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082F01LogY * q11EdgeS003G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F01LogY) * q11EdgeS003G021082F01LogP6) / ((1 : Rat) - (q11EdgeS003G021082F01LogY ^ 2))))) + ((q11EdgeS003G021082F01LogUp - q11EdgeS003G021082F01LogDown) / q11EdgeS003G021082F01LogDown)) + ((q11EdgeS003G021082F01LogK : Rat) * L2.hi))) = q11EdgeS003G021082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082F01LogValue : QI := ⟨((2975718754025 : Rat) / 1099511627776), ((2975718754027 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082F01LogValue_exact : logI q11EdgeS003G021082F01LogArgument = q11EdgeS003G021082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082F01LogArgument q11EdgeS003G021082F01LogK q11EdgeS003G021082F01LogPositive q11EdgeS003G021082F01LogValue q11EdgeS003G021082F01LogK_exact q11EdgeS003G021082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01LogArgument = N3.frac (389309823734266270070465599525941365454115241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (389309823734266270070465599525941365454115241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389309823734266270070465599525941365454115240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F01LogPositive.lo = N3.frac (2975718754025) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082F01LogPositive.hi = N3.frac (2975718754027) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082F01LogValue.lo = N3.frac (2975718754025) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082F01LogValue.hi = N3.frac (2975718754027) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2975718754025 : Int) * 1099511627776 = (2975718754025 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082F01LogPositive.lo = q11EdgeS003G021082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2975718754027 : Int) * 1099511627776 = (2975718754027 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082F01LogPositive.hi = q11EdgeS003G021082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082F01AtanMagnitude : Rat := ((19665238464755149089421 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082F01AtanReduced : Rat := ((1608794535850000000000 : Rat) / 19665238464755149089421)
def q11EdgeS003G021082F01AtanRatio : Rat := ((1608794535850000000000 : Rat) / 19665238464755149089421)
def q11EdgeS003G021082F01AtanDown : Rat := ((11243750629 : Rat) / 137438953472)
def q11EdgeS003G021082F01AtanUp : Rat := ((89950005033 : Rat) / 1099511627776)
def q11EdgeS003G021082F01AtanIndex : Nat := 0
theorem q11EdgeS003G021082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082F01AtanArgument = q11EdgeS003G021082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082F01AtanArgument = N3.frac (19665238464755149089421) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (19665238464755149089421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19665238464755149089421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082F01AtanMagnitude = N3.frac (19665238464755149089421) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19665238464755149089421 : Int) * 1608794535850000000000 = (19665238464755149089421 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082F01AtanArgument = q11EdgeS003G021082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082F01AtanMagnitude = q11EdgeS003G021082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G021082F01AtanMagnitude = N3.frac (19665238464755149089421) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (19665238464755149089421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18056443928905149089420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (19665238464755149089421 : Int) = (1608794535850000000000 : Int) * 1 * (19665238464755149089421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082F01AtanMagnitude) = N3.frac (1608794535850000000000) (19665238464755149089421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082F01AtanReduced = N3.frac (1608794535850000000000) (19665238464755149089421) := rfl
  have hInt14 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 19665238464755149089421 = (1608794535850000000000 : Int) * 19665238464755149089421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082F01AtanMagnitude) = q11EdgeS003G021082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082F01AtanIndex_exact : atIdx q11EdgeS003G021082F01AtanReduced = q11EdgeS003G021082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G021082F01AtanReduced = N3.frac (1608794535850000000000) (19665238464755149089421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19665238464755149089421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19665238464755149089420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1608794535850000000000 : Int) * 8 < (1 : Int) * 19665238464755149089421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6794882177955149089420 rfl
  have hBridge13 : q11EdgeS003G021082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G021082F01AtanIndex]
theorem q11EdgeS003G021082F01AtanRatio_exact : (q11EdgeS003G021082F01AtanReduced - (q11EdgeS003G021082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082F01AtanReduced * ((q11EdgeS003G021082F01AtanIndex : Rat) / 4)) = q11EdgeS003G021082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G021082F01AtanReduced = N3.frac (1608794535850000000000) (19665238464755149089421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G021082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G021082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G021082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 1 - (0 : Int) * 19665238464755149089421) * (19665238464755149089421 : Int) = (1608794535850000000000 : Int) * 19665238464755149089421 * 1 := rfl
  have hBridge16 : (q11EdgeS003G021082F01AtanReduced - ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1608794535850000000000) (19665238464755149089421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19665238464755149089421 * 1 := rfl
  have hBridge22 : (q11EdgeS003G021082F01AtanReduced * ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082F01AtanReduced * ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1608794535850000000000 : Int) * 1 * (19665238464755149089421 : Int) = (1608794535850000000000 : Int) * 19665238464755149089421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F01AtanReduced - ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F01AtanReduced * ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1608794535850000000000) (19665238464755149089421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082F01AtanRatio = N3.frac (1608794535850000000000) (19665238464755149089421) := rfl
  have hInt35 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19665238464755149089421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1608794535850000000000 : Int) * 19665238464755149089421 = (1608794535850000000000 : Int) * 19665238464755149089421 := rfl
  have hBridge38 : ((q11EdgeS003G021082F01AtanReduced - ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F01AtanReduced * ((q11EdgeS003G021082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082F01AtanDown_exact : rdn q11EdgeS003G021082F01AtanRatio = q11EdgeS003G021082F01AtanDown := by
  have hBridge1 : q11EdgeS003G021082F01AtanRatio = N3.frac (1608794535850000000000) (19665238464755149089421) := rfl
  have hInt2 : 0 < (19665238464755149089421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89950005032 : Int) * 19665238464755149089421 ≤ (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9362272528270832033528 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 < ((89950005032 : Int)+1) * 19665238464755149089421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10302965936484317055892 rfl
  have hBridge5 : (rdn q11EdgeS003G021082F01AtanRatio) = N3.frac (89950005032) 1099511627776 := root129_rdn_cert (89950005032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89950005032 : Int) * 137438953472 = (11243750629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082F01AtanRatio) = q11EdgeS003G021082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082F01AtanUp_exact : rup q11EdgeS003G021082F01AtanRatio = q11EdgeS003G021082F01AtanUp := by
  have hBridge1 : q11EdgeS003G021082F01AtanRatio = N3.frac (1608794535850000000000) (19665238464755149089421) := rfl
  have hInt2 : 0 < (19665238464755149089421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89950005033 : Int)-1) * 19665238464755149089421 < (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9362272528270832033527 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 ≤ (89950005033 : Int) * 19665238464755149089421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10302965936484317055893 rfl
  have hBridge5 : (rup q11EdgeS003G021082F01AtanRatio) = N3.frac (89950005033) 1099511627776 := root129_rup_cert (89950005033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F01AtanUp = N3.frac (89950005033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89950005033 : Int) * 1099511627776 = (89950005033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082F01AtanRatio) = q11EdgeS003G021082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082F01AtanH0 : Rat := ((8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G021082F01AtanH1 : Rat := ((146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G021082F01AtanH2 : Rat := ((4648597474074069943079885660331350970581056855104578000884662774860077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G021082F01AtanH3 : Rat := ((35141508003868935234575531612670188064196500559 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G021082F01AtanH4 : Rat := ((206646327892400148341855 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G021082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F01AtanP1 : Rat := ((126421928207137895641 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G021082F01AtanP2 : Rat := ((15982503931610728300502139506581806800881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G021082F01AtanP3 : Rat := ((2020538964612390648701499084292458166502453648318112644859721 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G021082F01AtanP4 : Rat := ((255440431923952387688469776932742486751013468967353203660102150563123383582376161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G021082F01AtanP5 : Rat := ((32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G021082F01AtanP6 : Rat := ((4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G021082F01AtanH6_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 6 0 = q11EdgeS003G021082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082F01AtanH5_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 5 1 = q11EdgeS003G021082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-126421928207137895641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH6)) = q11EdgeS003G021082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F01AtanDown ^ 2) 5 0 q11EdgeS003G021082F01AtanH6 q11EdgeS003G021082F01AtanH5 q11EdgeS003G021082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_188a7f038eb28924 : q11EdgeS003G021082F01AtanH4 = N3.frac (206646327892400148341855) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanH4_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 4 2 = q11EdgeS003G021082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH4 = N3.frac (206646327892400148341855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_188a7f038eb28924
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-126421928207137895641 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-126421928207137895641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH5) = N3.frac (-126421928207137895641) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-126421928207137895641 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206646327892400148341855 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH5)) = N3.frac (206646327892400148341855) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206646327892400148341855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206646327892400148341855 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH5)) = q11EdgeS003G021082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F01AtanDown ^ 2) 4 1 q11EdgeS003G021082F01AtanH5 q11EdgeS003G021082F01AtanH4 q11EdgeS003G021082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3c66c6ead8c4f11 : q11EdgeS003G021082F01AtanH3 = N3.frac (35141508003868935234575531612670188064196500559) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanH3_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 3 3 = q11EdgeS003G021082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH3 = N3.frac (35141508003868935234575531612670188064196500559) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f3c66c6ead8c4f11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F01AtanH4 = N3.frac (206646327892400148341855) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_188a7f038eb28924
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-126421928207137895641 : Int) * (206646327892400148341855 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-26124627229081688802435161600688080182354055 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH4) = N3.frac (-26124627229081688802435161600688080182354055) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-26124627229081688802435161600688080182354055 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35141508003868935234575531612670188064196500559 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH4)) = N3.frac (35141508003868935234575531612670188064196500559) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35141508003868935234575531612670188064196500559 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35141508003868935234575531612670188064196500559 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH4)) = q11EdgeS003G021082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F01AtanDown ^ 2) 3 2 q11EdgeS003G021082F01AtanH4 q11EdgeS003G021082F01AtanH3 q11EdgeS003G021082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0555f3bf95644c75 : q11EdgeS003G021082F01AtanH2 = N3.frac (4648597474074069943079885660331350970581056855104578000884662774860077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanH2_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 2 4 = q11EdgeS003G021082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH2 = N3.frac (4648597474074069943079885660331350970581056855104578000884662774860077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0555f3bf95644c75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F01AtanH3 = N3.frac (35141508003868935234575531612670188064196500559) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f3c66c6ead8c4f11
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-126421928207137895641 : Int) * (35141508003868935234575531612670188064196500559 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4442657201955680269234940698960008725315683220115236293307540163319 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH3) = N3.frac (-4442657201955680269234940698960008725315683220115236293307540163319) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4442657201955680269234940698960008725315683220115236293307540163319 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4648597474074069943079885660331350970581056855104578000884662774860077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH3)) = N3.frac (4648597474074069943079885660331350970581056855104578000884662774860077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4648597474074069943079885660331350970581056855104578000884662774860077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4648597474074069943079885660331350970581056855104578000884662774860077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH3)) = q11EdgeS003G021082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F01AtanDown ^ 2) 2 3 q11EdgeS003G021082F01AtanH3 q11EdgeS003G021082F01AtanH2 q11EdgeS003G021082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e73cebd6da92c72e : q11EdgeS003G021082F01AtanH1 = N3.frac (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanH1_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 1 5 = q11EdgeS003G021082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH1 = N3.frac (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e73cebd6da92c72e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F01AtanH2 = N3.frac (4648597474074069943079885660331350970581056855104578000884662774860077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0555f3bf95644c75
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-126421928207137895641 : Int) * (4648597474074069943079885660331350970581056855104578000884662774860077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-587684656131274635472780306172458674581456238724700408482364509716232548104900108003224357 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH2) = N3.frac (-587684656131274635472780306172458674581456238724700408482364509716232548104900108003224357) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-587684656131274635472780306172458674581456238724700408482364509716232548104900108003224357 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH2)) = N3.frac (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH2)) = q11EdgeS003G021082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F01AtanDown ^ 2) 1 4 q11EdgeS003G021082F01AtanH2 q11EdgeS003G021082F01AtanH1 q11EdgeS003G021082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75505265283013d2 : q11EdgeS003G021082F01AtanH0 = N3.frac (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanH0_exact : hsum (-q11EdgeS003G021082F01AtanDown ^ 2) 0 6 = q11EdgeS003G021082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge8 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (-126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F01AtanH0 = N3.frac (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_75505265283013d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F01AtanH1 = N3.frac (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e73cebd6da92c72e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-126421928207137895641 : Int) * (146460849885514439717030642825879527326321418429035072684314024178053167528560968369610773723 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-18515863049382906979944645112831937004388417730851318791347675344040384803334000504913762376683736307224039041443 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH1) = N3.frac (-18515863049382906979944645112831937004388417730851318791347675344040384803334000504913762376683736307224039041443) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-18515863049382906979944645112831937004388417730851318791347675344040384803334000504913762376683736307224039041443 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH1)) = N3.frac (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F01AtanDown ^ 2)) * q11EdgeS003G021082F01AtanH1)) = q11EdgeS003G021082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F01AtanDown ^ 2) 0 5 q11EdgeS003G021082F01AtanH1 q11EdgeS003G021082F01AtanH0 q11EdgeS003G021082F01AtanH1_exact hBridge33
theorem q11EdgeS003G021082F01AtanP0_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3250f1924fb16a6d : q11EdgeS003G021082F01AtanP1 = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanP1_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP1 = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3250f1924fb16a6d
  have hBridge2 : q11EdgeS003G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge10 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (126421928207137895641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01AtanP0 * (q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126421928207137895641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (126421928207137895641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F01AtanP0 * (q11EdgeS003G021082F01AtanDown ^ 2)) = q11EdgeS003G021082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01AtanDown ^ 2) 0 q11EdgeS003G021082F01AtanP0 q11EdgeS003G021082F01AtanP1 q11EdgeS003G021082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b76f32e0470f592 : q11EdgeS003G021082F01AtanP2 = N3.frac (15982503931610728300502139506581806800881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanP2_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP2 = N3.frac (15982503931610728300502139506581806800881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3b76f32e0470f592
  have hBridge2 : q11EdgeS003G021082F01AtanP1 = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3250f1924fb16a6d
  have hBridge3 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge10 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126421928207137895641 : Int) * (126421928207137895641 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (15982503931610728300502139506581806800881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01AtanP1 * (q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (15982503931610728300502139506581806800881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15982503931610728300502139506581806800881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (15982503931610728300502139506581806800881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F01AtanP1 * (q11EdgeS003G021082F01AtanDown ^ 2)) = q11EdgeS003G021082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01AtanDown ^ 2) 1 q11EdgeS003G021082F01AtanP1 q11EdgeS003G021082F01AtanP2 q11EdgeS003G021082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3605b47b7f5f6ffa : q11EdgeS003G021082F01AtanP3 = N3.frac (2020538964612390648701499084292458166502453648318112644859721) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanP3_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP3 = N3.frac (2020538964612390648701499084292458166502453648318112644859721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3605b47b7f5f6ffa
  have hBridge2 : q11EdgeS003G021082F01AtanP2 = N3.frac (15982503931610728300502139506581806800881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3b76f32e0470f592
  have hBridge3 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge10 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15982503931610728300502139506581806800881 : Int) * (126421928207137895641 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2020538964612390648701499084292458166502453648318112644859721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01AtanP2 * (q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (2020538964612390648701499084292458166502453648318112644859721) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2020538964612390648701499084292458166502453648318112644859721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2020538964612390648701499084292458166502453648318112644859721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F01AtanP2 * (q11EdgeS003G021082F01AtanDown ^ 2)) = q11EdgeS003G021082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01AtanDown ^ 2) 2 q11EdgeS003G021082F01AtanP2 q11EdgeS003G021082F01AtanP3 q11EdgeS003G021082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5fb56aad1e7ac589 : q11EdgeS003G021082F01AtanP4 = N3.frac (255440431923952387688469776932742486751013468967353203660102150563123383582376161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanP4_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP4 = N3.frac (255440431923952387688469776932742486751013468967353203660102150563123383582376161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5fb56aad1e7ac589
  have hBridge2 : q11EdgeS003G021082F01AtanP3 = N3.frac (2020538964612390648701499084292458166502453648318112644859721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3605b47b7f5f6ffa
  have hBridge3 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge10 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2020538964612390648701499084292458166502453648318112644859721 : Int) * (126421928207137895641 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (255440431923952387688469776932742486751013468967353203660102150563123383582376161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01AtanP3 * (q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (255440431923952387688469776932742486751013468967353203660102150563123383582376161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255440431923952387688469776932742486751013468967353203660102150563123383582376161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (255440431923952387688469776932742486751013468967353203660102150563123383582376161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F01AtanP3 * (q11EdgeS003G021082F01AtanDown ^ 2)) = q11EdgeS003G021082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01AtanDown ^ 2) 3 q11EdgeS003G021082F01AtanP3 q11EdgeS003G021082F01AtanP4 q11EdgeS003G021082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_130c8b3af1e73be7 : q11EdgeS003G021082F01AtanP5 = N3.frac (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanP5_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP5 = N3.frac (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_130c8b3af1e73be7
  have hBridge2 : q11EdgeS003G021082F01AtanP4 = N3.frac (255440431923952387688469776932742486751013468967353203660102150563123383582376161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5fb56aad1e7ac589
  have hBridge3 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge10 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255440431923952387688469776932742486751013468967353203660102150563123383582376161 : Int) * (126421928207137895641 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01AtanP4 * (q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F01AtanP4 * (q11EdgeS003G021082F01AtanDown ^ 2)) = q11EdgeS003G021082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01AtanDown ^ 2) 4 q11EdgeS003G021082F01AtanP4 q11EdgeS003G021082F01AtanP5 q11EdgeS003G021082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67aae5198a2da5a9 : q11EdgeS003G021082F01AtanP6 = N3.frac (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanP6_exact : (q11EdgeS003G021082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G021082F01AtanP6 = N3.frac (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_67aae5198a2da5a9
  have hBridge2 : q11EdgeS003G021082F01AtanP5 = N3.frac (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_130c8b3af1e73be7
  have hBridge3 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11243750629 : Int) * (11243750629 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126421928207137895641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F01AtanDown ^ 2) = (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanDown) := pow_two q11EdgeS003G021082F01AtanDown
  have hBridge10 : (q11EdgeS003G021082F01AtanDown ^ 2) = N3.frac (126421928207137895641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32293271945890203762135427098834257375854540997379214149631770486869602353111461906351453964024214201 : Int) * (126421928207137895641 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F01AtanP5 * (q11EdgeS003G021082F01AtanDown ^ 2)) = N3.frac (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F01AtanP5 * (q11EdgeS003G021082F01AtanDown ^ 2)) = q11EdgeS003G021082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F01AtanDown ^ 2) 5 q11EdgeS003G021082F01AtanP5 q11EdgeS003G021082F01AtanP6 q11EdgeS003G021082F01AtanP5_exact hBridge19
def q11EdgeS003G021082F01AtanSeries : QI := ⟨((22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Rat) / (45045 * 2 ^ 481)), ((22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G021082F01AtanShifted : QI := ⟨((22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Rat) / (45045 * 2 ^ 481)), ((22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G021082F01AtanPositive : QI := ⟨((7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639 : Rat) / (859165191650390625 * 2 ^ 481)), ((7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G021082F01AtanValue : QI := ⟨((1637358689261 : Rat) / 1099511627776), ((1637358689263 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ac21f2ab661371a3 : q11EdgeS003G021082F01AtanSeries.lo = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6cf7ce1b69f738f : q11EdgeS003G021082F01AtanSeries.hi = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanSeries_exact : atser q11EdgeS003G021082F01AtanRatio = q11EdgeS003G021082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082F01AtanRatio q11EdgeS003G021082F01AtanDown q11EdgeS003G021082F01AtanUp q11EdgeS003G021082F01AtanH0 q11EdgeS003G021082F01AtanP6 q11EdgeS003G021082F01AtanSeries
    q11EdgeS003G021082F01AtanDown_exact q11EdgeS003G021082F01AtanUp_exact q11EdgeS003G021082F01AtanH0_exact q11EdgeS003G021082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01AtanDown = N3.frac (11243750629) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G021082F01AtanUp = N3.frac (89950005033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082F01AtanH0 = N3.frac (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_75505265283013d2
  have hBridge7 : q11EdgeS003G021082F01AtanP6 = N3.frac (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_67aae5198a2da5a9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11243750629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11243750629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11243750629 : Int) * (8314488987445421198888394829191222130048913375003692913657433858207682389747315094255244475732217185042566365402717 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (93486040782403027708171323461519151386016189560964285075258614633748525682353597242093599360562892209886964962771043107058993 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanH0) = N3.frac (93486040782403027708171323461519151386016189560964285075258614633748525682353597242093599360562892209886964962771043107058993) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11243750629 : Int) * (4082577707516911630156252116663507055611045517519215626232420630032570047760947266093476283733958184244062977563768197841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) = N3.frac (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) / (13 : Rat)) = N3.frac (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((93486040782403027708171323461519151386016189560964285075258614633748525682353597242093599360562892209886964962771043107058993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanH0) - ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) / (13 : Rat))) = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((93486040782403027708171323461519151386016189560964285075258614633748525682353597242093599360562892209886964962771043107058993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (45903485666834653169706775105017888837872631016954311217037408359121285764998710864774354338030274802753880993498231562084940191989 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22956717971564408727243787731861505519196629099445945506824910832486193057994450060949956874211615686077362435282083929373976030938014756543070784541 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanH0) + ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) / (13 : Rat))) = N3.frac (22956717971564408727243787731861505519196629099445945506824910832486193057994450060949956874211615686077362435282083929373976030938014756543070784541) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89950005033 : Int) * 137438953472 - (11243750629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G021082F01AtanUp - q11EdgeS003G021082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((22956717971564408727243787731861505519196629099445945506824910832486193057994450060949956874211615686077362435282083929373976030938014756543070784541 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanH0) + ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F01AtanUp - q11EdgeS003G021082F01AtanDown)) = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082F01AtanSeries.lo = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac21f2ab661371a3
  have hBridge52 : q11EdgeS003G021082F01AtanSeries.hi = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6cf7ce1b69f738f
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanH0) - ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) / (13 : Rat))) = q11EdgeS003G021082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanH0) + ((q11EdgeS003G021082F01AtanDown * q11EdgeS003G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F01AtanUp - q11EdgeS003G021082F01AtanDown)) = q11EdgeS003G021082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_728afa6ac96b0be0 : q11EdgeS003G021082F01AtanShifted.lo = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f356a33f56db464b : q11EdgeS003G021082F01AtanShifted.hi = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanShifted_exact : atanS q11EdgeS003G021082F01AtanReduced = q11EdgeS003G021082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082F01AtanReduced q11EdgeS003G021082F01AtanRatio q11EdgeS003G021082F01AtanIndex q11EdgeS003G021082F01AtanSeries q11EdgeS003G021082F01AtanShifted
    q11EdgeS003G021082F01AtanIndex_exact q11EdgeS003G021082F01AtanRatio_exact q11EdgeS003G021082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01AtanSeries.lo = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac21f2ab661371a3
  have hBridge5 : q11EdgeS003G021082F01AtanSeries.hi = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6cf7ce1b69f738f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G021082F01AtanSeries.lo) = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G021082F01AtanSeries.hi) = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G021082F01AtanShifted.lo = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_728afa6ac96b0be0
  have hBridge17 : q11EdgeS003G021082F01AtanShifted.hi = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f356a33f56db464b
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G021082F01AtanSeries.lo) = q11EdgeS003G021082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G021082F01AtanSeries.hi) = q11EdgeS003G021082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G021082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0c8d0bd2eb6e3af0 : q11EdgeS003G021082F01AtanPositive.lo = N3.frac (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86333d1afb249c5d : q11EdgeS003G021082F01AtanPositive.hi = N3.frac (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F01AtanPositive_exact : atanP q11EdgeS003G021082F01AtanMagnitude = q11EdgeS003G021082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082F01AtanMagnitude q11EdgeS003G021082F01AtanReduced q11EdgeS003G021082F01AtanShifted q11EdgeS003G021082F01AtanPositive
    q11EdgeS003G021082F01AtanReduced_exact q11EdgeS003G021082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01AtanMagnitude = N3.frac (19665238464755149089421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (19665238464755149089421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18056443928905149089420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082F01AtanShifted.lo = N3.frac (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_728afa6ac96b0be0
  have hBridge24 : q11EdgeS003G021082F01AtanShifted.hi = N3.frac (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f356a33f56db464b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (22956717971820193495492972203617710917058466320148756249732412723309472167542043004177050698088399091385186496303056958950181187070952773186515684381 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F01AtanShifted.hi) = N3.frac (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (22956717971564090616088116567715039451245151325476299049491963339109458988754521350439605433145322799801799885477700844978691088193289507907540300771 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F01AtanShifted.lo) = N3.frac (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082F01AtanPositive.lo = N3.frac (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8d0bd2eb6e3af0
  have hBridge46 : q11EdgeS003G021082F01AtanPositive.hi = N3.frac (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_86333d1afb249c5d
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F01AtanShifted.hi) = q11EdgeS003G021082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F01AtanShifted.lo) = q11EdgeS003G021082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082F01AtanValue_exact : atanI q11EdgeS003G021082F01AtanArgument = q11EdgeS003G021082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082F01AtanArgument q11EdgeS003G021082F01AtanMagnitude q11EdgeS003G021082F01AtanPositive q11EdgeS003G021082F01AtanValue
    q11EdgeS003G021082F01AtanMagnitude_exact q11EdgeS003G021082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01AtanArgument = N3.frac (19665238464755149089421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (19665238464755149089421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19665238464755149089421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F01AtanPositive.lo = N3.frac (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8d0bd2eb6e3af0
  have hBridge10 : q11EdgeS003G021082F01AtanPositive.hi = N3.frac (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_86333d1afb249c5d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637358689261 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 766892872666142938585183879549071365833099403295727134109732453213602792904086068208259647407740938717554805378734387463417922077224562143623737393967892858404864 rfl
  have hInt13 : (7988193757504461380171584710040903233603297083364345397502551934479841111099476034124093782178515645938845831631799003560744297297433705044481968239903061237231639 : Int) * 1099511627776 < ((1637358689261 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4597302510366994194539512745818405144880310147803806919328481858245933567841776601100181072673397513465001503839243568481614352721113023748933062606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G021082F01AtanPositive.lo) = N3.frac (1637358689261) 1099511627776 := root129_rdn_cert (1637358689261 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637358689263 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 773564176619499857442422059863672510912860238502510343211749209415124479124200893368555302736806724955241299208478607238467048064263077357735643411404597911093247 rfl
  have hInt17 : (7988193757509346154967327646564197876365274383375651949677404409027483808122715721208305016551502243289282585762168305783576674540500509521453211607188511373725673 : Int) * 1099511627776 ≤ (1637358689263 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4590631206413637275682274565503803999800549312597023710226465102044411881621661775939885417344331727227315010009499348706565226734074508534821156588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G021082F01AtanPositive.hi) = N3.frac (1637358689263) 1099511627776 := root129_rup_cert (1637358689263 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082F01AtanValue.lo = N3.frac (1637358689261) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082F01AtanValue.hi = N3.frac (1637358689263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637358689261 : Int) * 1099511627776 = (1637358689261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082F01AtanPositive.lo) = q11EdgeS003G021082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637358689263 : Int) * 1099511627776 = (1637358689263 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082F01AtanPositive.hi) = q11EdgeS003G021082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082F01 : EV := ⟨⟨((2014455665479 : Rat) / 1099511627776), ((2014455665485 : Rat) / 1099511627776)⟩, ⟨((2975718754025 : Rat) / 2199023255552), ((2975718754027 : Rat) / 2199023255552)⟩, ⟨((1637358689261 : Rat) / 1099511627776), ((1637358689263 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082F01AtU_exact : edge q11EdgeS003G021082F01U q11EdgeS003G021082Y = q11EdgeS003G021082F01 := by
  refine q11Edge082_exact q11EdgeS003G021082F01U q11EdgeS003G021082Y q11EdgeS003G021082F01LogArgument q11EdgeS003G021082F01AtanArgument q11EdgeS003G021082F01LogValue q11EdgeS003G021082F01AtanValue q11EdgeS003G021082F01
    q11EdgeS003G021082F01LogArgument_exact q11EdgeS003G021082F01AtanArgument_exact q11EdgeS003G021082F01LogValue_exact q11EdgeS003G021082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F01U = N3.frac (19665238464755149089421) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (19665238464755149089421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19665238464755149089421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082F01LogValue.lo = N3.frac (2975718754025) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082F01LogValue.hi = N3.frac (2975718754027) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2975718754025 : Int) * (2199023255552 : Int) = (2975718754025 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) = N3.frac (2975718754025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2975718754027 : Int) * (2199023255552 : Int) = (2975718754027 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) = N3.frac (2975718754027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082F01AtanValue.lo = N3.frac (1637358689261) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082F01AtanValue.hi = N3.frac (1637358689263) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2975718754025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (776695498473 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) - (1 : Rat)) = N3.frac (776695498473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19665238464755149089421 : Int) * (776695498473 : Int) * (11212181385576430849884201943040000 : Int) = (15273902191973413763901275645954133 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) - (1 : Rat))) = N3.frac (15273902191973413763901275645954133) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1637358689261 : Int) * (8759516707481586601472032768 : Int) = (4115896425796273241416953125 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.lo) = N3.frac (4115896425796273241416953125) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15273902191973413763901275645954133 : Int) * 8759516707481586601472032768 + (4115896425796273241416953125 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (20542249616992643512914975645954133 : Int) * 11212181385576430849884201943040000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.lo)) = N3.frac (20542249616992643512914975645954133) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2975718754027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (776695498475 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) - (1 : Rat)) = N3.frac (776695498475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (448487255423057233995368077721600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19665238464755149089421 : Int) * (776695498475 : Int) * (448487255423057233995368077721600 : Int) = (610956087680509769633231437765319 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) - (1 : Rat))) = N3.frac (610956087680509769633231437765319) (448487255423057233995368077721600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1637358689263 : Int) * (8759516707481586601472032768 : Int) = (4115896425801300724341484375 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.hi) = N3.frac (4115896425801300724341484375) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (448487255423057233995368077721600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448487255423057233995368077721600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((610956087680509769633231437765319 : Int) * 8759516707481586601472032768 + (4115896425801300724341484375 : Int) * 448487255423057233995368077721600) * (448487255423057233995368077721600 : Int) = (821689984681536366719515437765319 : Int) * 448487255423057233995368077721600 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.hi)) = N3.frac (821689984681536366719515437765319) (448487255423057233995368077721600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2014455665479 : Int) * 11212181385576430849884201943040000 ≤ (20542249616992643512914975645954133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7868718981326175914957791148638208 rfl
  have hInt80 : (20542249616992643512914975645954133 : Int) * 1099511627776 < ((2014455665479 : Int)+1) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3343462404250254934926410794401791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.lo))) = N3.frac (2014455665479) 1099511627776 := root129_rdn_cert (2014455665479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (448487255423057233995368077721600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2014455665485 : Int)-1) * 448487255423057233995368077721600 < (821689984681536366719515437765319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85107278355783023111555088646143 rfl
  have hInt84 : (821689984681536366719515437765319 : Int) * 1099511627776 ≤ (2014455665485 : Int) * 448487255423057233995368077721600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363379977067274210883812989075456 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.hi))) = N3.frac (2014455665485) 1099511627776 := root129_rup_cert (2014455665485 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082F01.g.lo = N3.frac (2014455665479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2014455665479 : Int) * 1099511627776 = (2014455665479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.lo))) = q11EdgeS003G021082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082F01.g.hi = N3.frac (2014455665485) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2014455665485 : Int) * 1099511627776 = (2014455665485 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F01AtanValue.hi))) = q11EdgeS003G021082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082F01.l.lo = N3.frac (2975718754025) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2975718754025 : Int) * 2199023255552 = (2975718754025 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.lo) = q11EdgeS003G021082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082F01.l.hi = N3.frac (2975718754027) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2975718754027 : Int) * 2199023255552 = (2975718754027 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F01LogValue.hi) = q11EdgeS003G021082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082F01.a.lo = N3.frac (1637358689261) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637358689261 : Int) * 1099511627776 = (1637358689261 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082F01AtanValue.lo = q11EdgeS003G021082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082F01.a.hi = N3.frac (1637358689263) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637358689263 : Int) * 1099511627776 = (1637358689263 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082F01AtanValue.hi = q11EdgeS003G021082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082F01_exact : edge (q11EdgeS003G021082X + frequencyEdge 1) q11EdgeS003G021082Y = q11EdgeS003G021082F01 := by
  rw [q11EdgeS003G021082F01U_exact]
  exact q11EdgeS003G021082F01AtU_exact

end Li2Lean.P0.Q11Data
end
