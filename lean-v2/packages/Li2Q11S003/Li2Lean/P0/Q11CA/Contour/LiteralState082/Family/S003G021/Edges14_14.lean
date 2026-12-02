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
def q11EdgeS003G021082E0U : Rat := ((12017173790631039121921 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082E0LogArgument : Rat := ((147000685772810394628448021674574826702730241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082E0AtanArgument : Rat := ((12017173790631039121921 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082E0U_exact : q11EdgeS003G021082X = q11EdgeS003G021082E0U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082E0U = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12017173790631039121921 : Int) * 5098709782749406645000 = (12017173790631039121921 : Int) * 5098709782749406645000 := rfl
  have hBridge6 : q11EdgeS003G021082X = q11EdgeS003G021082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G021082E0LogArgument_exact : q11EdgeS003G021082E0U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082E0LogArgument := by
  have hBridge1 : q11EdgeS003G021082E0U = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12017173790631039121921 : Int) * (12017173790631039121921 : Int) * (25996841448704501507676213099570156025000000 : Int) = (144412465914229577693225521674574826702730241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082E0U * q11EdgeS003G021082E0U) = N3.frac (144412465914229577693225521674574826702730241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0U ^ 2) = (q11EdgeS003G021082E0U * q11EdgeS003G021082E0U) := pow_two q11EdgeS003G021082E0U
  have hBridge8 : (q11EdgeS003G021082E0U ^ 2) = N3.frac (144412465914229577693225521674574826702730241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144412465914229577693225521674574826702730241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (147000685772810394628448021674574826702730241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082E0U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (147000685772810394628448021674574826702730241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082E0LogArgument = N3.frac (147000685772810394628448021674574826702730241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147000685772810394628448021674574826702730241 : Int) * 25996841448704501507676213099570156025000000 = (147000685772810394628448021674574826702730241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082E0U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082E0AtanArgument_exact : q11EdgeS003G021082E0U / q11EdgeS003G021082Y = q11EdgeS003G021082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G021082E0U = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12017173790631039121921 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (12017173790631039121921 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082E0U / q11EdgeS003G021082Y) = N3.frac (12017173790631039121921) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082E0AtanArgument = N3.frac (12017173790631039121921) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12017173790631039121921 : Int) * 1608794535850000000000 = (12017173790631039121921 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082E0U / q11EdgeS003G021082Y) = q11EdgeS003G021082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082E0LogK : Int := 3
def q11EdgeS003G021082E0LogDown : Rat := ((97144591835 : Rat) / 137438953472)
def q11EdgeS003G021082E0LogUp : Rat := ((777156734681 : Rat) / 1099511627776)
def q11EdgeS003G021082E0LogY : Rat := ((-40294361637 : Rat) / 234583545307)
theorem q11EdgeS003G021082E0LogK_exact : logRed q11EdgeS003G021082E0LogArgument = q11EdgeS003G021082E0LogK := by
  have hBridge1 : q11EdgeS003G021082E0LogArgument = N3.frac (147000685772810394628448021674574826702730241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2816871617186432183106880804318556828736639 : Int) * 147000685772810394628448021674574826702730241 + (15928168053700457807628279347546910583934242 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082E0LogArgument.num = (147000685772810394628448021674574826702730241 : Int) ∧ q11EdgeS003G021082E0LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (-2816871617186432183106880804318556828736639) (15928168053700457807628279347546910583934242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 147000685772810394628448021674574826702730241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147000685772810394628448021674574826702730241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147000685772810394628448021674574826702730241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147000685772810394628448021674574826702730241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (147000685772810394628448021674574826702730241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082E0LogArgument / pow2z (2 : Int)) = N3.frac (147000685772810394628448021674574826702730241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (103987365794818006030704852398280624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103987365794818006030704852398280624099999999 rfl
  have hInt41 : (4 : Int) * 103987365794818006030704852398280624100000000 < (147000685772810394628448021674574826702730241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25052594139159159762524655430601983708190722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G021082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G021082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147000685772810394628448021674574826702730241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G021082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G021082E0LogDown_exact : rdn (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK) = q11EdgeS003G021082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G021082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogArgument = N3.frac (147000685772810394628448021674574826702730241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (207974731589636012061409704796561248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147000685772810394628448021674574826702730241 : Int) * 1 * (207974731589636012061409704796561248200000000 : Int) = (147000685772810394628448021674574826702730241 : Int) * 25996841448704501507676213099570156025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK) = N3.frac (147000685772810394628448021674574826702730241) (207974731589636012061409704796561248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207974731589636012061409704796561248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (777156734680 : Int) * 207974731589636012061409704796561248200000000 ≤ (147000685772810394628448021674574826702730241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100072656755549210660423716895010569330774016 rfl
  have hInt18 : (147000685772810394628448021674574826702730241 : Int) * 1099511627776 < ((777156734680 : Int)+1) * 207974731589636012061409704796561248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107902074834086801400985987901550678869225983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK)) = N3.frac (777156734680) 1099511627776 := root129_rdn_cert (777156734680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082E0LogDown = N3.frac (97144591835) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (777156734680 : Int) * 137438953472 = (97144591835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK)) = q11EdgeS003G021082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082E0LogUp_exact : rup (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK) = q11EdgeS003G021082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G021082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogArgument = N3.frac (147000685772810394628448021674574826702730241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (207974731589636012061409704796561248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147000685772810394628448021674574826702730241 : Int) * 1 * (207974731589636012061409704796561248200000000 : Int) = (147000685772810394628448021674574826702730241 : Int) * 25996841448704501507676213099570156025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK) = N3.frac (147000685772810394628448021674574826702730241) (207974731589636012061409704796561248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207974731589636012061409704796561248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((777156734681 : Int)-1) * 207974731589636012061409704796561248200000000 < (147000685772810394628448021674574826702730241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100072656755549210660423716895010569330774015 rfl
  have hInt18 : (147000685772810394628448021674574826702730241 : Int) * 1099511627776 ≤ (777156734681 : Int) * 207974731589636012061409704796561248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107902074834086801400985987901550678869225984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK)) = N3.frac (777156734681) 1099511627776 := root129_rup_cert (777156734681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082E0LogUp = N3.frac (777156734681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (777156734681 : Int) * 1099511627776 = (777156734681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082E0LogArgument / pow2z q11EdgeS003G021082E0LogK)) = q11EdgeS003G021082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082E0LogY_exact : logCoordinate q11EdgeS003G021082E0LogDown = q11EdgeS003G021082E0LogY := by
  have hBridge1 : q11EdgeS003G021082E0LogDown = N3.frac (97144591835) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((97144591835 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40294361637 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082E0LogDown - (1 : Rat)) = N3.frac (-40294361637) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((97144591835 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (234583545307 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082E0LogDown + (1 : Rat)) = N3.frac (234583545307) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-40294361637 : Int) * 137438953472 * (234583545307 : Int) = (-40294361637 : Int) * 137438953472 * (234583545307 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082E0LogDown - (1 : Rat)) / (q11EdgeS003G021082E0LogDown + (1 : Rat))) = N3.frac (-40294361637) (234583545307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082E0LogDown = ((q11EdgeS003G021082E0LogDown - (1 : Rat)) / (q11EdgeS003G021082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082E0LogDown = N3.frac (-40294361637) (234583545307) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt23 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-40294361637 : Int) * 234583545307 = (-40294361637 : Int) * 234583545307 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082E0LogDown = q11EdgeS003G021082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082E0LogH0 : Rat := ((196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068 : Rat) / 194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865)
def q11EdgeS003G021082E0LogH1 : Rat := ((3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361 : Rat) / 10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155)
def q11EdgeS003G021082E0LogH2 : Rat := ((13108234895753088678822218428420837322103371975879816415536297794326368 : Rat) / 64157288799256191238569840186977382997126984140093987690274584894945865)
def q11EdgeS003G021082E0LogH3 : Rat := ((34093504645581585215636204184717003327391263431 : Rat) / 233174421238664850948021239731840899060385278077)
def q11EdgeS003G021082E0LogH4 : Rat := ((619936557234414574844660 : Rat) / 5447914533151330850700651)
def q11EdgeS003G021082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082E0LogP1 : Rat := ((1623635579733337319769 : Rat) / 55029439728801321724249)
def q11EdgeS003G021082E0LogP2 : Rat := ((2636192495776010369108680547067980558213361 : Rat) / 3028239236865777285039236879634297390394614001)
def q11EdgeS003G021082E0LogP3 : Rat := ((4280215931167955989205306551814869551854355106770605634985233609 : Rat) / 166642308569496600619661922563577618174355802961283084909804116610249)
def q11EdgeS003G021082E0LogP4 : Rat := ((6949510874785750447775159088030399828614448137290338038189026188671934163716398916321 : Rat) / 9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001)
def q11EdgeS003G021082E0LogP5 : Rat := ((11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849 : Rat) / 504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249)
def q11EdgeS003G021082E0LogP6 : Rat := ((18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881 : Rat) / 27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001)
theorem q11EdgeS003G021082E0LogH6_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 6 0 = q11EdgeS003G021082E0LogH6 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082E0LogH5_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 5 1 = q11EdgeS003G021082E0LogH5 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1623635579733337319769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55029439728801321724249 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH6)) = q11EdgeS003G021082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 5 0 q11EdgeS003G021082E0LogH6 q11EdgeS003G021082E0LogH5 q11EdgeS003G021082E0LogH6_exact hBridge32
theorem q11EdgeS003G021082E0LogH4_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 4 2 = q11EdgeS003G021082E0LogH4 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH4 = N3.frac (619936557234414574844660) (5447914533151330850700651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (605323837016814538966739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1623635579733337319769 : Int) * (1 : Int) * (605323837016814538966739 : Int) = (1623635579733337319769 : Int) * 55029439728801321724249 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH5) = N3.frac (1623635579733337319769) (605323837016814538966739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (605323837016814538966739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5447914533151330850700651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 605323837016814538966739 + (1623635579733337319769 : Int) * 9) * (5447914533151330850700651 : Int) = (619936557234414574844660 : Int) * 9 * 605323837016814538966739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH5)) = N3.frac (619936557234414574844660) (5447914533151330850700651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5447914533151330850700651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5447914533151330850700651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619936557234414574844660 : Int) * 5447914533151330850700651 = (619936557234414574844660 : Int) * 5447914533151330850700651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH5)) = q11EdgeS003G021082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 4 1 q11EdgeS003G021082E0LogH5 q11EdgeS003G021082E0LogH4 q11EdgeS003G021082E0LogH5_exact hBridge32
theorem q11EdgeS003G021082E0LogH3_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 3 3 = q11EdgeS003G021082E0LogH3 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH3 = N3.frac (34093504645581585215636204184717003327391263431) (233174421238664850948021239731840899060385278077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E0LogH4 = N3.frac (619936557234414574844660) (5447914533151330850700651) := rfl
  have hInt19 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5447914533151330850700651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33310631605523550135431605675977271294340754011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1623635579733337319769 : Int) * (619936557234414574844660 : Int) * (33310631605523550135431605675977271294340754011 : Int) = (111839005722576440029228358391390290435787060 : Int) * 55029439728801321724249 * 5447914533151330850700651 := rfl
  have hBridge23 : ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH4) = N3.frac (111839005722576440029228358391390290435787060) (33310631605523550135431605675977271294340754011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33310631605523550135431605675977271294340754011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233174421238664850948021239731840899060385278077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33310631605523550135431605675977271294340754011 + (111839005722576440029228358391390290435787060 : Int) * 7) * (233174421238664850948021239731840899060385278077 : Int) = (34093504645581585215636204184717003327391263431 : Int) * 7 * 33310631605523550135431605675977271294340754011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH4)) = N3.frac (34093504645581585215636204184717003327391263431) (233174421238664850948021239731840899060385278077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233174421238664850948021239731840899060385278077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233174421238664850948021239731840899060385278077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34093504645581585215636204184717003327391263431 : Int) * 233174421238664850948021239731840899060385278077 = (34093504645581585215636204184717003327391263431 : Int) * 233174421238664850948021239731840899060385278077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH4)) = q11EdgeS003G021082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 3 2 q11EdgeS003G021082E0LogH4 q11EdgeS003G021082E0LogH3 q11EdgeS003G021082E0LogH4_exact hBridge32
theorem q11EdgeS003G021082E0LogH2_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 2 4 = q11EdgeS003G021082E0LogH2 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH2 = N3.frac (13108234895753088678822218428420837322103371975879816415536297794326368) (64157288799256191238569840186977382997126984140093987690274584894945865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E0LogH3 = N3.frac (34093504645581585215636204184717003327391263431) (233174421238664850948021239731840899060385278077) := rfl
  have hInt19 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (233174421238664850948021239731840899060385278077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12831457759851238247713968037395476599425396828018797538054916978989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1623635579733337319769 : Int) * (34093504645581585215636204184717003327391263431 : Int) * (12831457759851238247713968037395476599425396828018797538054916978989173 : Int) = (55355427180370086221650078205072144535595029572203775496276163067439 : Int) * 55029439728801321724249 * 233174421238664850948021239731840899060385278077 := rfl
  have hBridge23 : ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH3) = N3.frac (55355427180370086221650078205072144535595029572203775496276163067439) (12831457759851238247713968037395476599425396828018797538054916978989173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12831457759851238247713968037395476599425396828018797538054916978989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64157288799256191238569840186977382997126984140093987690274584894945865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12831457759851238247713968037395476599425396828018797538054916978989173 + (55355427180370086221650078205072144535595029572203775496276163067439 : Int) * 5) * (64157288799256191238569840186977382997126984140093987690274584894945865 : Int) = (13108234895753088678822218428420837322103371975879816415536297794326368 : Int) * 5 * 12831457759851238247713968037395476599425396828018797538054916978989173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH3)) = N3.frac (13108234895753088678822218428420837322103371975879816415536297794326368) (64157288799256191238569840186977382997126984140093987690274584894945865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64157288799256191238569840186977382997126984140093987690274584894945865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64157288799256191238569840186977382997126984140093987690274584894945865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13108234895753088678822218428420837322103371975879816415536297794326368 : Int) * 64157288799256191238569840186977382997126984140093987690274584894945865 = (13108234895753088678822218428420837322103371975879816415536297794326368 : Int) * 64157288799256191238569840186977382997126984140093987690274584894945865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH3)) = q11EdgeS003G021082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 2 3 q11EdgeS003G021082E0LogH3 q11EdgeS003G021082E0LogH2 q11EdgeS003G021082E0LogH3_exact hBridge32
theorem q11EdgeS003G021082E0LogH1_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 1 5 = q11EdgeS003G021082E0LogH1 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH1 = N3.frac (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361) (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E0LogH2 = N3.frac (13108234895753088678822218428420837322103371975879816415536297794326368) (64157288799256191238569840186977382997126984140093987690274584894945865) := rfl
  have hInt19 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64157288799256191238569840186977382997126984140093987690274584894945865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3530539657141968696277481715479843419391008459998537454201484592035531701176605471067312780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1623635579733337319769 : Int) * (13108234895753088678822218428420837322103371975879816415536297794326368 : Int) * (3530539657141968696277481715479843419391008459998537454201484592035531701176605471067312780385 : Int) = (21282996564246828623431904828624399195082934072892049906601911750640672817871397123964368992 : Int) * 55029439728801321724249 * 64157288799256191238569840186977382997126984140093987690274584894945865 := rfl
  have hBridge23 : ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH2) = N3.frac (21282996564246828623431904828624399195082934072892049906601911750640672817871397123964368992) (3530539657141968696277481715479843419391008459998537454201484592035531701176605471067312780385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3530539657141968696277481715479843419391008459998537454201484592035531701176605471067312780385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3530539657141968696277481715479843419391008459998537454201484592035531701176605471067312780385 + (21282996564246828623431904828624399195082934072892049906601911750640672817871397123964368992 : Int) * 3) * (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 : Int) = (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361 : Int) * 3 * 3530539657141968696277481715479843419391008459998537454201484592035531701176605471067312780385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH2)) = N3.frac (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361) (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361 : Int) * 10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 = (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361 : Int) * 10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH2)) = q11EdgeS003G021082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 1 4 q11EdgeS003G021082E0LogH2 q11EdgeS003G021082E0LogH1 q11EdgeS003G021082E0LogH2_exact hBridge32
theorem q11EdgeS003G021082E0LogH0_exact : hsum (q11EdgeS003G021082E0LogY ^ 2) 0 6 = q11EdgeS003G021082E0LogH0 := by
  have hBridge1 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt2 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge6 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge8 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E0LogH0 = N3.frac (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068) (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E0LogH1 = N3.frac (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361) (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155) := rfl
  have hInt19 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1623635579733337319769 : Int) * (3594388646834709182147777429965716616976257262217213603921290327287453719630219662439205887361 : Int) * (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) = (1945325764796799632243670469420781124308525472881251633117604715189156205518867160765306490751825727787027017513203 : Int) * 55029439728801321724249 * 10591618971425906088832445146439530258173025379995612362604453776106595103529816413201938341155 := rfl
  have hBridge23 : ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH1) = N3.frac (1945325764796799632243670469420781124308525472881251633117604715189156205518867160765306490751825727787027017513203) (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 + (1945325764796799632243670469420781124308525472881251633117604715189156205518867160765306490751825727787027017513203 : Int) * 1) * (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) = (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068 : Int) * 1 * 194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH1)) = N3.frac (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068) (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068 : Int) * 194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 = (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068 : Int) * 194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082E0LogY ^ 2) * q11EdgeS003G021082E0LogH1)) = q11EdgeS003G021082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 0 5 q11EdgeS003G021082E0LogH1 q11EdgeS003G021082E0LogH0 q11EdgeS003G021082E0LogH1_exact hBridge32
theorem q11EdgeS003G021082E0LogP0_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082E0LogP0 := by
  have hBridge1 : q11EdgeS003G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082E0LogP1_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082E0LogP1 := by
  have hBridge1 : q11EdgeS003G021082E0LogP1 = N3.frac (1623635579733337319769) (55029439728801321724249) := rfl
  have hBridge2 : q11EdgeS003G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt4 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge8 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge10 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1623635579733337319769 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 1 * 55029439728801321724249 := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogP0 * (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1623635579733337319769 : Int) * 55029439728801321724249 = (1623635579733337319769 : Int) * 55029439728801321724249 := rfl
  have hBridge19 : (q11EdgeS003G021082E0LogP0 * (q11EdgeS003G021082E0LogY ^ 2)) = q11EdgeS003G021082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 0 q11EdgeS003G021082E0LogP0 q11EdgeS003G021082E0LogP1 q11EdgeS003G021082E0LogP0_exact hBridge19
theorem q11EdgeS003G021082E0LogP2_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082E0LogP2 := by
  have hBridge1 : q11EdgeS003G021082E0LogP2 = N3.frac (2636192495776010369108680547067980558213361) (3028239236865777285039236879634297390394614001) := rfl
  have hBridge2 : q11EdgeS003G021082E0LogP1 = N3.frac (1623635579733337319769) (55029439728801321724249) := rfl
  have hBridge3 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt4 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge8 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge10 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge9.trans hBridge8
  have hInt11 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3028239236865777285039236879634297390394614001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1623635579733337319769 : Int) * (1623635579733337319769 : Int) * (3028239236865777285039236879634297390394614001 : Int) = (2636192495776010369108680547067980558213361 : Int) * 55029439728801321724249 * 55029439728801321724249 := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogP1 * (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (2636192495776010369108680547067980558213361) (3028239236865777285039236879634297390394614001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3028239236865777285039236879634297390394614001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3028239236865777285039236879634297390394614001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2636192495776010369108680547067980558213361 : Int) * 3028239236865777285039236879634297390394614001 = (2636192495776010369108680547067980558213361 : Int) * 3028239236865777285039236879634297390394614001 := rfl
  have hBridge19 : (q11EdgeS003G021082E0LogP1 * (q11EdgeS003G021082E0LogY ^ 2)) = q11EdgeS003G021082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 1 q11EdgeS003G021082E0LogP1 q11EdgeS003G021082E0LogP2 q11EdgeS003G021082E0LogP1_exact hBridge19
theorem q11EdgeS003G021082E0LogP3_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082E0LogP3 := by
  have hBridge1 : q11EdgeS003G021082E0LogP3 = N3.frac (4280215931167955989205306551814869551854355106770605634985233609) (166642308569496600619661922563577618174355802961283084909804116610249) := rfl
  have hBridge2 : q11EdgeS003G021082E0LogP2 = N3.frac (2636192495776010369108680547067980558213361) (3028239236865777285039236879634297390394614001) := rfl
  have hBridge3 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt4 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge8 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge10 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge9.trans hBridge8
  have hInt11 : (3028239236865777285039236879634297390394614001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166642308569496600619661922563577618174355802961283084909804116610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2636192495776010369108680547067980558213361 : Int) * (1623635579733337319769 : Int) * (166642308569496600619661922563577618174355802961283084909804116610249 : Int) = (4280215931167955989205306551814869551854355106770605634985233609 : Int) * 3028239236865777285039236879634297390394614001 * 55029439728801321724249 := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogP2 * (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (4280215931167955989205306551814869551854355106770605634985233609) (166642308569496600619661922563577618174355802961283084909804116610249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166642308569496600619661922563577618174355802961283084909804116610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166642308569496600619661922563577618174355802961283084909804116610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4280215931167955989205306551814869551854355106770605634985233609 : Int) * 166642308569496600619661922563577618174355802961283084909804116610249 = (4280215931167955989205306551814869551854355106770605634985233609 : Int) * 166642308569496600619661922563577618174355802961283084909804116610249 := rfl
  have hBridge19 : (q11EdgeS003G021082E0LogP2 * (q11EdgeS003G021082E0LogY ^ 2)) = q11EdgeS003G021082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 2 q11EdgeS003G021082E0LogP2 q11EdgeS003G021082E0LogP3 q11EdgeS003G021082E0LogP2_exact hBridge19
theorem q11EdgeS003G021082E0LogP4_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082E0LogP4 := by
  have hBridge1 : q11EdgeS003G021082E0LogP4 = N3.frac (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321) (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001) := rfl
  have hBridge2 : q11EdgeS003G021082E0LogP3 = N3.frac (4280215931167955989205306551814869551854355106770605634985233609) (166642308569496600619661922563577618174355802961283084909804116610249) := rfl
  have hBridge3 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt4 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge8 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge10 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge9.trans hBridge8
  have hInt11 : (166642308569496600619661922563577618174355802961283084909804116610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4280215931167955989205306551814869551854355106770605634985233609 : Int) * (1623635579733337319769 : Int) * (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 : Int) = (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321 : Int) * 166642308569496600619661922563577618174355802961283084909804116610249 * 55029439728801321724249 := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogP3 * (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321) (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321 : Int) * 9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 = (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321 : Int) * 9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 := rfl
  have hBridge19 : (q11EdgeS003G021082E0LogP3 * (q11EdgeS003G021082E0LogY ^ 2)) = q11EdgeS003G021082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 3 q11EdgeS003G021082E0LogP3 q11EdgeS003G021082E0LogP4 q11EdgeS003G021082E0LogP3_exact hBridge19
theorem q11EdgeS003G021082E0LogP5_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082E0LogP5 := by
  have hBridge1 : q11EdgeS003G021082E0LogP5 = N3.frac (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849) (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249) := rfl
  have hBridge2 : q11EdgeS003G021082E0LogP4 = N3.frac (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321) (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001) := rfl
  have hBridge3 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt4 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge8 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge10 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge9.trans hBridge8
  have hInt11 : (9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6949510874785750447775159088030399828614448137290338038189026188671934163716398916321 : Int) * (1623635579733337319769 : Int) * (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 : Int) = (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849 : Int) * 9170232875693425185136316144103489401015606389606590790133726213079303119939234989785228001 * 55029439728801321724249 := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogP4 * (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849) (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849 : Int) * 504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 = (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849 : Int) * 504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 := rfl
  have hBridge19 : (q11EdgeS003G021082E0LogP4 * (q11EdgeS003G021082E0LogY ^ 2)) = q11EdgeS003G021082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 4 q11EdgeS003G021082E0LogP4 q11EdgeS003G021082E0LogP5 q11EdgeS003G021082E0LogP4_exact hBridge19
theorem q11EdgeS003G021082E0LogP6_exact : (q11EdgeS003G021082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082E0LogP6 := by
  have hBridge1 : q11EdgeS003G021082E0LogP6 = N3.frac (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881) (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001) := rfl
  have hBridge2 : q11EdgeS003G021082E0LogP5 = N3.frac (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849) (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249) := rfl
  have hBridge3 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hInt4 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge8 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge10 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge9.trans hBridge8
  have hInt11 : (504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11283473118045894107843830483196076970087716008664425841610314686396049098744381655548827814386258250049849 : Int) * (1623635579733337319769 : Int) * (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 : Int) = (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881 : Int) * 504632777332043764251051671866762447486376117085346895441101638707425717109290483244659932979888114531950915496249 * 55029439728801321724249 := rfl
  have hBridge15 : (q11EdgeS003G021082E0LogP5 * (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881) (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881 : Int) * 27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 = (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881 : Int) * 27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 := rfl
  have hBridge19 : (q11EdgeS003G021082E0LogP5 * (q11EdgeS003G021082E0LogY ^ 2)) = q11EdgeS003G021082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0LogY ^ 2) 5 q11EdgeS003G021082E0LogP5 q11EdgeS003G021082E0LogP6 q11EdgeS003G021082E0LogP5_exact hBridge19
def q11EdgeS003G021082E0LogPositive : QI := ⟨((952431168865 : Rat) / 549755813888), ((952431169123 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082E0LogPositive_exact : logPos q11EdgeS003G021082E0LogArgument q11EdgeS003G021082E0LogK = q11EdgeS003G021082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082E0LogArgument q11EdgeS003G021082E0LogK q11EdgeS003G021082E0LogDown q11EdgeS003G021082E0LogUp q11EdgeS003G021082E0LogY q11EdgeS003G021082E0LogH0 q11EdgeS003G021082E0LogP6 q11EdgeS003G021082E0LogPositive
    q11EdgeS003G021082E0LogDown_exact q11EdgeS003G021082E0LogUp_exact q11EdgeS003G021082E0LogY_exact q11EdgeS003G021082E0LogH0_exact q11EdgeS003G021082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E0LogDown = N3.frac (97144591835) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G021082E0LogUp = N3.frac (777156734681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082E0LogY = N3.frac (-40294361637) (234583545307) := rfl
  have hBridge7 : q11EdgeS003G021082E0LogH0 = N3.frac (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068) (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865) := rfl
  have hBridge8 : q11EdgeS003G021082E0LogP6 = N3.frac (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881) (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (97144591835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97144591834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (234583545307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234583545306 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-40294361637 : Int) * 1 < (0 : Int) * 234583545307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40294361636 rfl
  have hBridge16 : q11EdgeS003G021082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082E0LogY) = N3.frac (40294361637) (234583545307) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-40294361637) (234583545307))
  have hInt18 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-40294361637 : Int) * (196228945037633648868898564138124323406563330550739806377941735617548057292595703209959380688008749822588129483569068 : Int) * (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) = (-7906920074993406822243274745251620706210006620554680136084143394688924943774646387574425025523178434771625680714314075459044316 : Int) * 234583545307 * 194283619272836849236654893668703542282254805077858554744824130902358901087076836049194074197256924094801102466055865 := rfl
  have hBridge22 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0) = N3.frac (-7906920074993406822243274745251620706210006620554680136084143394688924943774646387574425025523178434771625680714314075459044316) (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7906920074993406822243274745251620706210006620554680136084143394688924943774646387574425025523178434771625680714314075459044316 : Int) * (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) = (-15813840149986813644486549490503241412420013241109360272168286789377849887549292775148850051046356869543251361428628150918088632 : Int) * 1 * 45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) = N3.frac (-15813840149986813644486549490503241412420013241109360272168286789377849887549292775148850051046356869543251361428628150918088632) (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6514305061446463642667055346826204663790165236666739044889262295755507911828105127540650515513515197849419240784894836724174934401864720821229039307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40294361637 : Int) * (18320248417423972562435043479943296288026325740654986110670330006242622888818598694408132477709725299574910204773791476303164881 : Int) * (6514305061446463642667055346826204663790165236666739044889262295755507911828105127540650515513515197849419240784894836724174934401864720821229039307 : Int) = (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * 234583545307 * 27769659005371320175155764028774418542257167885299834240727384283719478008255972851830109609783889776436642559131100056787560342171842001 := rfl
  have hBridge32 : ((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) = N3.frac (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197) (6514305061446463642667055346826204663790165236666739044889262295755507911828105127540650515513515197849419240784894836724174934401864720821229039307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (234583545307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-40294361637 : Int) * (-40294361637 : Int) * (55029439728801321724249 : Int) = (1623635579733337319769 : Int) * 234583545307 * 234583545307 := rfl
  have hBridge37 : (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) = N3.frac (1623635579733337319769) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082E0LogY ^ 2) = (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogY) := pow_two q11EdgeS003G021082E0LogY
  have hBridge39 : (q11EdgeS003G021082E0LogY ^ 2) = N3.frac (1623635579733337319769) (55029439728801321724249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55029439728801321724249 - (1623635579733337319769 : Int) * 1) * (55029439728801321724249 : Int) = (53405804149067984404480 : Int) * 1 * 55029439728801321724249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2)) = N3.frac (53405804149067984404480) (55029439728801321724249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6514305061446463642667055346826204663790165236666739044889262295755507911828105127540650515513515197849419240784894836724174934401864720821229039307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55029439728801321724249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6322101442308656496930662391749821228128686118487477152331758004461190782066160272076016096319624666451384038669241642064430361658046793736928624640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53405804149067984404480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * 55029439728801321724249 * (6322101442308656496930662391749821228128686118487477152331758004461190782066160272076016096319624666451384038669241642064430361658046793736928624640 : Int) = (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * 6514305061446463642667055346826204663790165236666739044889262295755507911828105127540650515513515197849419240784894836724174934401864720821229039307 * (53405804149067984404480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))) = N3.frac (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197) (6322101442308656496930662391749821228128686118487477152331758004461190782066160272076016096319624666451384038669241642064430361658046793736928624640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6322101442308656496930662391749821228128686118487477152331758004461190782066160272076016096319624666451384038669241642064430361658046793736928624640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * (3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 : Int) = (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * 1 * 6322101442308656496930662391749821228128686118487477152331758004461190782066160272076016096319624666451384038669241642064430361658046793736928624640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2)))) = N3.frac (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197) (3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G021082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G021082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((777156734681 : Int) * 137438953472 - (97144591835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G021082E0LogUp - q11EdgeS003G021082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (777156734680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (97144591835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (777156734680 : Int) = (1 : Int) * 1099511627776 * (97144591835 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082E0LogUp - q11EdgeS003G021082E0LogDown) / q11EdgeS003G021082E0LogDown) = N3.frac (1) (777156734680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48680181105776655026366100416473623456590883112353574072954536634351169021909434094985323941661109931675657097753160643896113784766960311774350409728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15813840149986813644486549490503241412420013241109360272168286789377849887549292775148850051046356869543251361428628150918088632 : Int) * 3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 - (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * 45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555) * (48680181105776655026366100416473623456590883112353574072954536634351169021909434094985323941661109931675657097753160643896113784766960311774350409728 : Int) = (-16891017009265594789877887491914117387337899179319141405741461694395352606046097956327603071748764004029160485403881407371318524874710039842969438461 : Int) * 45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 * 3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) = N3.frac (-16891017009265594789877887491914117387337899179319141405741461694395352606046097956327603071748764004029160485403881407371318524874710039842969438461) (48680181105776655026366100416473623456590883112353574072954536634351169021909434094985323941661109931675657097753160643896113784766960311774350409728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48680181105776655026366100416473623456590883112353574072954536634351169021909434094985323941661109931675657097753160643896113784766960311774350409728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16891017009265594789877887491914117387337899179319141405741461694395352606046097956327603071748764004029160485403881407371318524874710039842969438461 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 48680181105776655026366100416473623456590883112353574072954536634351169021909434094985323941661109931675657097753160643896113784766960311774350409728) * (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 : Int) = (40214812201778522896502826631743401868382271242643909943586110278456368468742576029636104203368026894648545963002783837558729734632814220827812914413721841095913439 : Int) * 48680181105776655026366100416473623456590883112353574072954536634351169021909434094985323941661109931675657097753160643896113784766960311774350409728 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogK : Rat) * L2.lo)) = N3.frac (40214812201778522896502826631743401868382271242643909943586110278456368468742576029636104203368026894648545963002783837558729734632814220827812914413721841095913439) (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15813840149986813644486549490503241412420013241109360272168286789377849887549292775148850051046356869543251361428628150918088632 : Int) * 3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 + (738202715011358482383923203302654136883572482370313883590562381757672714245470259484057339730640512732999594162956877525787841562652070197 : Int) * 45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555) * (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 : Int) = (-84455084932644755837640231172446413628080758816525544743678970399030156239548891787835595398198989701627163466137469535761233485402222598566428381967 : Int) * 45575740204097461417325961614055584858920710249100285939519991335280408066335020521536328985288139308512234383499565436820575555 * 3161050721154328248465331195874910614064343059243738576165879002230595391033080136038008048159812333225692019334620821032215180829023396868464312320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) = N3.frac (-84455084932644755837640231172446413628080758816525544743678970399030156239548891787835595398198989701627163466137469535761233485402222598566428381967) (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (777156734680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-84455084932644755837640231172446413628080758816525544743678970399030156239548891787835595398198989701627163466137469535761233485402222598566428381967 : Int) * 777156734680 + (1 : Int) * 243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640) * (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 : Int) = (-84455084932331561735772085633271954727434166639093197184675806012574977044791719430020485779447809866958828388590666174012405716472052476600633103119 : Int) * 243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 * 777156734680 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogUp - q11EdgeS003G021082E0LogDown) / q11EdgeS003G021082E0LogDown)) = N3.frac (-84455084932331561735772085633271954727434166639093197184675806012574977044791719430020485779447809866958828388590666174012405716472052476600633103119) (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-84455084932331561735772085633271954727434166639093197184675806012574977044791719430020485779447809866958828388590666174012405716472052476600633103119 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640) * (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 : Int) = (40214812212650067945631125824447152672773256804372350628465448133422254546292804949727046311009690604728860017258618179735102430972211187025080045833619340626382881 : Int) * 243400905528883275131830502082368117282954415561767870364772683171755845109547170474926619708305549658378285488765803219480568923834801558871752048640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogUp - q11EdgeS003G021082E0LogDown) / q11EdgeS003G021082E0LogDown)) + ((q11EdgeS003G021082E0LogK : Rat) * L2.hi)) = N3.frac (40214812212650067945631125824447152672773256804372350628465448133422254546292804949727046311009690604728860017258618179735102430972211187025080045833619340626382881) (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1904862337730 : Int) * 23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 ≤ (40214812201778522896502826631743401868382271242643909943586110278456368468742576029636104203368026894648545963002783837558729734632814220827812914413721841095913439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20537869834834336220189906019888733848565319772362040681638459232570446837456798654159209429093286039793244663484521608295802799498164875331154213851397056484081664 rfl
  have hInt115 : (40214812201778522896502826631743401868382271242643909943586110278456368468742576029636104203368026894648545963002783837558729734632814220827812914413721841095913439 : Int) * 1099511627776 < ((1904862337730 : Int)+1) * 23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2674649384457663132439803422475779289533818064262855402648486412929340026780716840657248291501649344802462799662241546638180900666134284564909786148602943515918335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogK : Rat) * L2.lo))) = N3.frac (1904862337730) 1099511627776 := root129_rdn_cert (1904862337730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1904862338246 : Int)-1) * 23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 < (40214812212650067945631125824447152672773256804372350628465448133422254546292804949727046311009690604728860017258618179735102430972211187025080045833619340626382881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19480665306624804851937292678766371044460879416485592336459057877608182085758705550149357709895008461126299054247210656666712076677329919051808077670048939330502655 rfl
  have hInt119 : (40214812212650067945631125824447152672773256804372350628465448133422254546292804949727046311009690604728860017258618179735102430972211187025080045833619340626382881 : Int) * 1099511627776 ≤ (1904862338246 : Int) * 23212519219291999352629709442364513138099137836624896084286945645499786864237515494816457720594935384595707463146763154933983700164299159896064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3731853912667194500692416763598142093638258420139303747827887767891604778478809944667100010699926923469408408899552498267271623486969240844255922329951060669497344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogUp - q11EdgeS003G021082E0LogDown) / q11EdgeS003G021082E0LogDown)) + ((q11EdgeS003G021082E0LogK : Rat) * L2.hi))) = N3.frac (1904862338246) 1099511627776 := root129_rup_cert (1904862338246 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082E0LogPositive.lo = N3.frac (952431168865) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G021082E0LogPositive.hi = N3.frac (952431169123) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1904862337730 : Int) * 549755813888 = (952431168865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogK : Rat) * L2.lo))) = q11EdgeS003G021082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1904862338246 : Int) * 549755813888 = (952431169123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082E0LogY * q11EdgeS003G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E0LogY) * q11EdgeS003G021082E0LogP6) / ((1 : Rat) - (q11EdgeS003G021082E0LogY ^ 2))))) + ((q11EdgeS003G021082E0LogUp - q11EdgeS003G021082E0LogDown) / q11EdgeS003G021082E0LogDown)) + ((q11EdgeS003G021082E0LogK : Rat) * L2.hi))) = q11EdgeS003G021082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082E0LogValue : QI := ⟨((952431168865 : Rat) / 549755813888), ((952431169123 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082E0LogValue_exact : logI q11EdgeS003G021082E0LogArgument = q11EdgeS003G021082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082E0LogArgument q11EdgeS003G021082E0LogK q11EdgeS003G021082E0LogPositive q11EdgeS003G021082E0LogValue q11EdgeS003G021082E0LogK_exact q11EdgeS003G021082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E0LogArgument = N3.frac (147000685772810394628448021674574826702730241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (147000685772810394628448021674574826702730241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147000685772810394628448021674574826702730240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082E0LogPositive.lo = N3.frac (952431168865) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G021082E0LogPositive.hi = N3.frac (952431169123) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082E0LogValue.lo = N3.frac (952431168865) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G021082E0LogValue.hi = N3.frac (952431169123) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (952431168865 : Int) * 549755813888 = (952431168865 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G021082E0LogPositive.lo = q11EdgeS003G021082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (952431169123 : Int) * 549755813888 = (952431169123 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082E0LogPositive.hi = q11EdgeS003G021082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082E0AtanMagnitude : Rat := ((12017173790631039121921 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082E0AtanReduced : Rat := ((1608794535850000000000 : Rat) / 12017173790631039121921)
def q11EdgeS003G021082E0AtanRatio : Rat := ((-5581995647231039121921 : Rat) / 49677489698374156487684)
def q11EdgeS003G021082E0AtanDown : Rat := ((-3860821293 : Rat) / 34359738368)
def q11EdgeS003G021082E0AtanUp : Rat := ((-123546281375 : Rat) / 1099511627776)
def q11EdgeS003G021082E0AtanIndex : Nat := 1
theorem q11EdgeS003G021082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082E0AtanArgument = q11EdgeS003G021082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082E0AtanArgument = N3.frac (12017173790631039121921) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (12017173790631039121921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12017173790631039121921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082E0AtanMagnitude = N3.frac (12017173790631039121921) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12017173790631039121921 : Int) * 1608794535850000000000 = (12017173790631039121921 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082E0AtanArgument = q11EdgeS003G021082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082E0AtanMagnitude = q11EdgeS003G021082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G021082E0AtanMagnitude = N3.frac (12017173790631039121921) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (12017173790631039121921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10408379254781039121920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (12017173790631039121921 : Int) = (1608794535850000000000 : Int) * 1 * (12017173790631039121921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082E0AtanMagnitude) = N3.frac (1608794535850000000000) (12017173790631039121921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082E0AtanReduced = N3.frac (1608794535850000000000) (12017173790631039121921) := rfl
  have hInt14 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 12017173790631039121921 = (1608794535850000000000 : Int) * 12017173790631039121921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082E0AtanMagnitude) = q11EdgeS003G021082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082E0AtanIndex_exact : atIdx q11EdgeS003G021082E0AtanReduced = q11EdgeS003G021082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G021082E0AtanReduced = N3.frac (1608794535850000000000) (12017173790631039121921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12017173790631039121921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12017173790631039121920 rfl
  have hInt12 : (1 : Int) * 12017173790631039121921 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853182496168960878079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12017173790631039121921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12017173790631039121920 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1608794535850000000000 : Int) * 8 < (3 : Int) * 12017173790631039121921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23181165085093117365762 rfl
  have hBridge25 : q11EdgeS003G021082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082E0AtanIndex]
theorem q11EdgeS003G021082E0AtanRatio_exact : (q11EdgeS003G021082E0AtanReduced - (q11EdgeS003G021082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082E0AtanReduced * ((q11EdgeS003G021082E0AtanIndex : Rat) / 4)) = q11EdgeS003G021082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G021082E0AtanReduced = N3.frac (1608794535850000000000) (12017173790631039121921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48068695162524156487684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (1 : Int) * 12017173790631039121921) * (48068695162524156487684 : Int) = (-5581995647231039121921 : Int) * 12017173790631039121921 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082E0AtanReduced - ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5581995647231039121921) (48068695162524156487684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (1 : Int) * (12017173790631039121921 : Int) = (402198633962500000000 : Int) * 12017173790631039121921 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082E0AtanReduced * ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (402198633962500000000) (12017173790631039121921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12017173790631039121921 + (402198633962500000000 : Int) * 1) * (12017173790631039121921 : Int) = (12419372424593539121921 : Int) * 1 * 12017173790631039121921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082E0AtanReduced * ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12419372424593539121921) (12017173790631039121921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48068695162524156487684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12017173790631039121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49677489698374156487684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12419372424593539121921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5581995647231039121921 : Int) * 12017173790631039121921 * (49677489698374156487684 : Int) = (-5581995647231039121921 : Int) * 48068695162524156487684 * (12419372424593539121921 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082E0AtanReduced - ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082E0AtanReduced * ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5581995647231039121921) (49677489698374156487684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082E0AtanRatio = N3.frac (-5581995647231039121921) (49677489698374156487684) := rfl
  have hInt35 : (49677489698374156487684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49677489698374156487684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5581995647231039121921 : Int) * 49677489698374156487684 = (-5581995647231039121921 : Int) * 49677489698374156487684 := rfl
  have hBridge38 : ((q11EdgeS003G021082E0AtanReduced - ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082E0AtanReduced * ((q11EdgeS003G021082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082E0AtanDown_exact : rdn q11EdgeS003G021082E0AtanRatio = q11EdgeS003G021082E0AtanDown := by
  have hBridge1 : q11EdgeS003G021082E0AtanRatio = N3.frac (-5581995647231039121921) (49677489698374156487684) := rfl
  have hInt2 : 0 < (49677489698374156487684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123546281376 : Int) * 49677489698374156487684 ≤ (-5581995647231039121921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3128415058766908495488 rfl
  have hInt4 : (-5581995647231039121921 : Int) * 1099511627776 < ((-123546281376 : Int)+1) * 49677489698374156487684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46549074639607247992195 rfl
  have hBridge5 : (rdn q11EdgeS003G021082E0AtanRatio) = N3.frac (-123546281376) 1099511627776 := root129_rdn_cert (-123546281376 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123546281376 : Int) * 34359738368 = (-3860821293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082E0AtanRatio) = q11EdgeS003G021082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082E0AtanUp_exact : rup q11EdgeS003G021082E0AtanRatio = q11EdgeS003G021082E0AtanUp := by
  have hBridge1 : q11EdgeS003G021082E0AtanRatio = N3.frac (-5581995647231039121921) (49677489698374156487684) := rfl
  have hInt2 : 0 < (49677489698374156487684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123546281375 : Int)-1) * 49677489698374156487684 < (-5581995647231039121921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3128415058766908495487 rfl
  have hInt4 : (-5581995647231039121921 : Int) * 1099511627776 ≤ (-123546281375 : Int) * 49677489698374156487684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46549074639607247992196 rfl
  have hBridge5 : (rup q11EdgeS003G021082E0AtanRatio) = N3.frac (-123546281375) 1099511627776 := root129_rup_cert (-123546281375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082E0AtanUp = N3.frac (-123546281375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123546281375 : Int) * 1099511627776 = (-123546281375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082E0AtanRatio) = q11EdgeS003G021082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082E0AtanH0 : Rat := ((125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819 : Rat) / (55 * 2 ^ 350))
def q11EdgeS003G021082E0AtanH1 : Rat := ((106044600614000644491117637428163537690303529073144376617349658618407870804475042014447 : Rat) / (165 * 2 ^ 280))
def q11EdgeS003G021082E0AtanH2 : Rat := ((17938897771807219079791194947173158215400285633021286683363448739 : Rat) / (55 * 2 ^ 210))
def q11EdgeS003G021082E0AtanH3 : Rat := ((15182758428931850937750380772880337570577015 : Rat) / (77 * 2 ^ 140))
def q11EdgeS003G021082E0AtanH4 : Rat := ((12852354358383184611023 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G021082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082E0AtanP1 : Rat := ((14905941056482191849 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G021082E0AtanP2 : Rat := ((222187078779321441693987814067242038801 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G021082E0AtanP3 : Rat := ((3311907499796530639908032815004367127101522562875983933049 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G021082E0AtanP4 : Rat := ((49367097976488392512810954634411256312178986178175371519339833810115189517601 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G021082E0AtanP5 : Rat := ((735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G021082E0AtanP6 : Rat := ((10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G021082E0AtanH6_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 6 0 = q11EdgeS003G021082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082E0AtanH5_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 5 1 = q11EdgeS003G021082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14905941056482191849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH6)) = q11EdgeS003G021082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E0AtanDown ^ 2) 5 0 q11EdgeS003G021082E0AtanH6 q11EdgeS003G021082E0AtanH5 q11EdgeS003G021082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_074dd77023118bcb : q11EdgeS003G021082E0AtanH4 = N3.frac (12852354358383184611023) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanH4_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 4 2 = q11EdgeS003G021082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH4 = N3.frac (12852354358383184611023) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_074dd77023118bcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14905941056482191849 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-14905941056482191849 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH5) = N3.frac (-14905941056482191849) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-14905941056482191849 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12852354358383184611023 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH5)) = N3.frac (12852354358383184611023) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12852354358383184611023 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12852354358383184611023 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH5)) = q11EdgeS003G021082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E0AtanDown ^ 2) 4 1 q11EdgeS003G021082E0AtanH5 q11EdgeS003G021082E0AtanH4 q11EdgeS003G021082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42b45657e4688a23 : q11EdgeS003G021082E0AtanH3 = N3.frac (15182758428931850937750380772880337570577015) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanH3_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 3 3 = q11EdgeS003G021082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH3 = N3.frac (15182758428931850937750380772880337570577015) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_42b45657e4688a23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E0AtanH4 = N3.frac (12852354358383184611023) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_074dd77023118bcb
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14905941056482191849 : Int) * (12852354358383184611023 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-21286270722564638865060791366487280683503 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH4) = N3.frac (-21286270722564638865060791366487280683503) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-21286270722564638865060791366487280683503 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15182758428931850937750380772880337570577015 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH4)) = N3.frac (15182758428931850937750380772880337570577015) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15182758428931850937750380772880337570577015 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15182758428931850937750380772880337570577015 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH4)) = q11EdgeS003G021082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E0AtanDown ^ 2) 3 2 q11EdgeS003G021082E0AtanH4 q11EdgeS003G021082E0AtanH3 q11EdgeS003G021082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f75fe07dd0d1f393 : q11EdgeS003G021082E0AtanH2 = N3.frac (17938897771807219079791194947173158215400285633021286683363448739) (((55 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanH2_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 2 4 = q11EdgeS003G021082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH2 = N3.frac (17938897771807219079791194947173158215400285633021286683363448739) (((55 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f75fe07dd0d1f393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E0AtanH3 = N3.frac (15182758428931850937750380772880337570577015) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_42b45657e4688a23
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14905941056482191849 : Int) * (15182758428931850937750380772880337570577015 : Int) * (((11 * 2 ^ 210 : Nat) : Int) : Int) = (-32330471745209476782693212191539467881961777789618362694250105 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH3) = N3.frac (-32330471745209476782693212191539467881961777789618362694250105) (((11 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 210 : Nat) : Int) + (-32330471745209476782693212191539467881961777789618362694250105 : Int) * 5) * (((55 * 2 ^ 210 : Nat) : Int) : Int) = (17938897771807219079791194947173158215400285633021286683363448739 : Int) * 5 * ((11 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH3)) = N3.frac (17938897771807219079791194947173158215400285633021286683363448739) (((55 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (17938897771807219079791194947173158215400285633021286683363448739 : Int) * ((55 * 2 ^ 210 : Nat) : Int) = (17938897771807219079791194947173158215400285633021286683363448739 : Int) * ((55 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH3)) = q11EdgeS003G021082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E0AtanDown ^ 2) 2 3 q11EdgeS003G021082E0AtanH3 q11EdgeS003G021082E0AtanH2 q11EdgeS003G021082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f1c210589f0717f : q11EdgeS003G021082E0AtanH1 = N3.frac (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447) (((165 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanH1_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 1 5 = q11EdgeS003G021082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH1 = N3.frac (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447) (((165 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_9f1c210589f0717f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E0AtanH2 = N3.frac (17938897771807219079791194947173158215400285633021286683363448739) (((55 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f75fe07dd0d1f393
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14905941056482191849 : Int) * (17938897771807219079791194947173158215400285633021286683363448739 : Int) * (((55 * 2 ^ 280 : Nat) : Int) : Int) = (-267396152804818136484255815710000725009615691574432350500007972410621627270475128411 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((55 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH2) = N3.frac (-267396152804818136484255815710000725009615691574432350500007972410621627270475128411) (((55 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 280 : Nat) : Int) + (-267396152804818136484255815710000725009615691574432350500007972410621627270475128411 : Int) * 3) * (((165 * 2 ^ 280 : Nat) : Int) : Int) = (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447 : Int) * 3 * ((55 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH2)) = N3.frac (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447) (((165 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447 : Int) * ((165 * 2 ^ 280 : Nat) : Int) = (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447 : Int) * ((165 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH2)) = q11EdgeS003G021082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E0AtanDown ^ 2) 1 4 q11EdgeS003G021082E0AtanH2 q11EdgeS003G021082E0AtanH1 q11EdgeS003G021082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d0412ec71952340 : q11EdgeS003G021082E0AtanH0 = N3.frac (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819) (((55 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanH0_exact : hsum (-q11EdgeS003G021082E0AtanDown ^ 2) 0 6 = q11EdgeS003G021082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge8 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (-14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E0AtanH0 = N3.frac (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819) (((55 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4d0412ec71952340
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E0AtanH1 = N3.frac (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447) (((165 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_9f1c210589f0717f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14905941056482191849 : Int) * (106044600614000644491117637428163537690303529073144376617349658618407870804475042014447 : Int) * (((55 * 2 ^ 350 : Nat) : Int) : Int) = (-526898188703496285725714041706849601602698856008780346163694473837594105382232384649944473473110294547501 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((165 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH1) = N3.frac (-526898188703496285725714041706849601602698856008780346163694473837594105382232384649944473473110294547501) (((55 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 350 : Nat) : Int) + (-526898188703496285725714041706849601602698856008780346163694473837594105382232384649944473473110294547501 : Int) * 1) * (((55 * 2 ^ 350 : Nat) : Int) : Int) = (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819 : Int) * 1 * ((55 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH1)) = N3.frac (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819) (((55 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819 : Int) * ((55 * 2 ^ 350 : Nat) : Int) = (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819 : Int) * ((55 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082E0AtanDown ^ 2)) * q11EdgeS003G021082E0AtanH1)) = q11EdgeS003G021082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E0AtanDown ^ 2) 0 5 q11EdgeS003G021082E0AtanH1 q11EdgeS003G021082E0AtanH0 q11EdgeS003G021082E0AtanH1_exact hBridge33
theorem q11EdgeS003G021082E0AtanP0_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_86c128b62f9031a9 : q11EdgeS003G021082E0AtanP1 = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanP1_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP1 = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_86c128b62f9031a9
  have hBridge2 : q11EdgeS003G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge10 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14905941056482191849 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0AtanP0 * (q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14905941056482191849 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (14905941056482191849 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E0AtanP0 * (q11EdgeS003G021082E0AtanDown ^ 2)) = q11EdgeS003G021082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0AtanDown ^ 2) 0 q11EdgeS003G021082E0AtanP0 q11EdgeS003G021082E0AtanP1 q11EdgeS003G021082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae22a4d5c4d49836 : q11EdgeS003G021082E0AtanP2 = N3.frac (222187078779321441693987814067242038801) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanP2_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP2 = N3.frac (222187078779321441693987814067242038801) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ae22a4d5c4d49836
  have hBridge2 : q11EdgeS003G021082E0AtanP1 = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_86c128b62f9031a9
  have hBridge3 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge10 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14905941056482191849 : Int) * (14905941056482191849 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (222187078779321441693987814067242038801 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0AtanP1 * (q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (222187078779321441693987814067242038801) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222187078779321441693987814067242038801 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (222187078779321441693987814067242038801 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E0AtanP1 * (q11EdgeS003G021082E0AtanDown ^ 2)) = q11EdgeS003G021082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0AtanDown ^ 2) 1 q11EdgeS003G021082E0AtanP1 q11EdgeS003G021082E0AtanP2 q11EdgeS003G021082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bad043820020874b : q11EdgeS003G021082E0AtanP3 = N3.frac (3311907499796530639908032815004367127101522562875983933049) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanP3_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP3 = N3.frac (3311907499796530639908032815004367127101522562875983933049) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_bad043820020874b
  have hBridge2 : q11EdgeS003G021082E0AtanP2 = N3.frac (222187078779321441693987814067242038801) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ae22a4d5c4d49836
  have hBridge3 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge10 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222187078779321441693987814067242038801 : Int) * (14905941056482191849 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (3311907499796530639908032815004367127101522562875983933049 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0AtanP2 * (q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (3311907499796530639908032815004367127101522562875983933049) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3311907499796530639908032815004367127101522562875983933049 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (3311907499796530639908032815004367127101522562875983933049 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E0AtanP2 * (q11EdgeS003G021082E0AtanDown ^ 2)) = q11EdgeS003G021082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0AtanDown ^ 2) 2 q11EdgeS003G021082E0AtanP2 q11EdgeS003G021082E0AtanP3 q11EdgeS003G021082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd09032438911b2c : q11EdgeS003G021082E0AtanP4 = N3.frac (49367097976488392512810954634411256312178986178175371519339833810115189517601) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanP4_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP4 = N3.frac (49367097976488392512810954634411256312178986178175371519339833810115189517601) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_dd09032438911b2c
  have hBridge2 : q11EdgeS003G021082E0AtanP3 = N3.frac (3311907499796530639908032815004367127101522562875983933049) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_bad043820020874b
  have hBridge3 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge10 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3311907499796530639908032815004367127101522562875983933049 : Int) * (14905941056482191849 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (49367097976488392512810954634411256312178986178175371519339833810115189517601 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0AtanP3 * (q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (49367097976488392512810954634411256312178986178175371519339833810115189517601) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49367097976488392512810954634411256312178986178175371519339833810115189517601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (49367097976488392512810954634411256312178986178175371519339833810115189517601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E0AtanP3 * (q11EdgeS003G021082E0AtanDown ^ 2)) = q11EdgeS003G021082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0AtanDown ^ 2) 3 q11EdgeS003G021082E0AtanP3 q11EdgeS003G021082E0AtanP4 q11EdgeS003G021082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_306d3b47500e3a44 : q11EdgeS003G021082E0AtanP5 = N3.frac (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanP5_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP5 = N3.frac (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_306d3b47500e3a44
  have hBridge2 : q11EdgeS003G021082E0AtanP4 = N3.frac (49367097976488392512810954634411256312178986178175371519339833810115189517601) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_dd09032438911b2c
  have hBridge3 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge10 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49367097976488392512810954634411256312178986178175371519339833810115189517601 : Int) * (14905941056482191849 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0AtanP4 * (q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E0AtanP4 * (q11EdgeS003G021082E0AtanDown ^ 2)) = q11EdgeS003G021082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0AtanDown ^ 2) 4 q11EdgeS003G021082E0AtanP4 q11EdgeS003G021082E0AtanP5 q11EdgeS003G021082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6825f8f285ed1d0a : q11EdgeS003G021082E0AtanP6 = N3.frac (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanP6_exact : (q11EdgeS003G021082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G021082E0AtanP6 = N3.frac (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_6825f8f285ed1d0a
  have hBridge2 : q11EdgeS003G021082E0AtanP5 = N3.frac (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_306d3b47500e3a44
  have hBridge3 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3860821293 : Int) * (-3860821293 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14905941056482191849 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E0AtanDown ^ 2) = (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanDown) := pow_two q11EdgeS003G021082E0AtanDown
  have hBridge10 : (q11EdgeS003G021082E0AtanDown ^ 2) = N3.frac (14905941056482191849) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (735863052567117264917198911164414286254869785601303308062380552645585325243881738663133444234249 : Int) * (14905941056482191849 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E0AtanP5 * (q11EdgeS003G021082E0AtanDown ^ 2)) = N3.frac (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E0AtanP5 * (q11EdgeS003G021082E0AtanDown ^ 2)) = q11EdgeS003G021082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E0AtanDown ^ 2) 5 q11EdgeS003G021082E0AtanP5 q11EdgeS003G021082E0AtanP6 q11EdgeS003G021082E0AtanP5_exact hBridge19
def q11EdgeS003G021082E0AtanSeries : QI := ⟨((-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219 : Rat) / (715 * 2 ^ 455)), ((-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869 : Rat) / (715 * 2 ^ 455))⟩
def q11EdgeS003G021082E0AtanShifted : QI := ⟨((844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789 : Rat) / (68187713623046875 * 2 ^ 455)), ((844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163 : Rat) / (68187713623046875 * 2 ^ 455))⟩
def q11EdgeS003G021082E0AtanPositive : QI := ⟨((9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597 : Rat) / (68187713623046875 * 2 ^ 455)), ((9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531 : Rat) / (68187713623046875 * 2 ^ 455))⟩
def q11EdgeS003G021082E0AtanValue : QI := ⟨((1580782164813 : Rat) / 1099511627776), ((1580782164815 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1bdec2a8f693555a : q11EdgeS003G021082E0AtanSeries.lo = N3.frac (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219) (((715 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5873edb16f8bc102 : q11EdgeS003G021082E0AtanSeries.hi = N3.frac (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869) (((715 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanSeries_exact : atser q11EdgeS003G021082E0AtanRatio = q11EdgeS003G021082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082E0AtanRatio q11EdgeS003G021082E0AtanDown q11EdgeS003G021082E0AtanUp q11EdgeS003G021082E0AtanH0 q11EdgeS003G021082E0AtanP6 q11EdgeS003G021082E0AtanSeries
    q11EdgeS003G021082E0AtanDown_exact q11EdgeS003G021082E0AtanUp_exact q11EdgeS003G021082E0AtanH0_exact q11EdgeS003G021082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E0AtanDown = N3.frac (-3860821293) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G021082E0AtanUp = N3.frac (-123546281375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082E0AtanH0 = N3.frac (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819) (((55 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4d0412ec71952340
  have hBridge7 : q11EdgeS003G021082E0AtanP6 = N3.frac (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_6825f8f285ed1d0a
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3860821293 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3860821292 rfl
  have hBridge11 : q11EdgeS003G021082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-3860821293 : Int) * (125615525690750436852869435199907932142208375548246681459403691692443164079484432059201075947583802465956819 : Int) * (((55 * 2 ^ 385 : Nat) : Int) : Int) = (-484979096318237819750610223568688256054237200359611336595054087968991775070366239756175350586941696462471994413746967 : Int) * 34359738368 * ((55 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanH0) = N3.frac (-484979096318237819750610223568688256054237200359611336595054087968991775070366239756175350586941696462471994413746967) (((55 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082E0AtanDown) = N3.frac (3860821293) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3860821293) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3860821293 : Int) * (10968731287208506600623826161014386650554555684819635573928980107700215602725706650814077071521289754035994914436401 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) = N3.frac (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) / (13 : Rat)) = N3.frac (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-484979096318237819750610223568688256054237200359611336595054087968991775070366239756175350586941696462471994413746967 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493 : Int) * ((55 * 2 ^ 385 : Nat) : Int)) * (((715 * 2 ^ 455 : Nat) : Int) : Int) = (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219 : Int) * ((55 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanH0) - (((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) / (13 : Rat))) = N3.frac (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219) (((715 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-484979096318237819750610223568688256054237200359611336595054087968991775070366239756175350586941696462471994413746967 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (42348311310849900814419515125574790459795978846105845888325282069582425659694237075934704541872479385204901854095770075086493 : Int) * ((55 * 2 ^ 385 : Nat) : Int)) * (((715 * 2 ^ 455 : Nat) : Int) : Int) = (-7443309345371051657118023452276229234466005467010639915822772981279449796128145076649155178903199219618326144407513441301059511055427537989 : Int) * ((55 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanH0) + (((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) / (13 : Rat))) = N3.frac (-7443309345371051657118023452276229234466005467010639915822772981279449796128145076649155178903199219618326144407513441301059511055427537989) (((715 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-123546281375 : Int) * 34359738368 - (-3860821293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G021082E0AtanUp - q11EdgeS003G021082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-7443309345371051657118023452276229234466005467010639915822772981279449796128145076649155178903199219618326144407513441301059511055427537989 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 455 : Nat) : Int)) * (((715 * 2 ^ 455 : Nat) : Int) : Int) = (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869 : Int) * ((715 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanH0) + (((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G021082E0AtanUp - q11EdgeS003G021082E0AtanDown)) = N3.frac (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869) (((715 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082E0AtanSeries.lo = N3.frac (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1bdec2a8f693555a
  have hBridge53 : q11EdgeS003G021082E0AtanSeries.hi = N3.frac (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5873edb16f8bc102
  have hInt54 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219 : Int) * ((715 * 2 ^ 455 : Nat) : Int) = (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219 : Int) * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanH0) - (((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) / (13 : Rat))) = q11EdgeS003G021082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869 : Int) * ((715 * 2 ^ 455 : Nat) : Int) = (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869 : Int) * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082E0AtanDown * q11EdgeS003G021082E0AtanH0) + (((-q11EdgeS003G021082E0AtanDown) * q11EdgeS003G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G021082E0AtanUp - q11EdgeS003G021082E0AtanDown)) = q11EdgeS003G021082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_30d45691138d94aa : q11EdgeS003G021082E0AtanShifted.lo = N3.frac (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad0cd385e87ac2ba : q11EdgeS003G021082E0AtanShifted.hi = N3.frac (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanShifted_exact : atanS q11EdgeS003G021082E0AtanReduced = q11EdgeS003G021082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082E0AtanReduced q11EdgeS003G021082E0AtanRatio q11EdgeS003G021082E0AtanIndex q11EdgeS003G021082E0AtanSeries q11EdgeS003G021082E0AtanShifted
    q11EdgeS003G021082E0AtanIndex_exact q11EdgeS003G021082E0AtanRatio_exact q11EdgeS003G021082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082E0AtanSeries.lo = N3.frac (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1bdec2a8f693555a
  have hBridge9 : q11EdgeS003G021082E0AtanSeries.hi = N3.frac (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869) (((715 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5873edb16f8bc102
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 455 : Nat) : Int) + (-7443309345375709971362216941365815381129818693961217473495844624327165577155799143471721544981552037117932117139885980505010045763687052219 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) = (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789 : Int) * 1000000000000000000000 * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082E0AtanSeries.lo) = N3.frac (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 455 : Nat) : Int) + (-7443309345310551814854339900500149945474846261445544319237881964090518738384631458635207964533277903078883401538261893576529373303422028869 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) = (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163 : Int) * 1000000000000000000000 * ((715 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082E0AtanSeries.hi) = N3.frac (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082E0AtanShifted.lo = N3.frac (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_30d45691138d94aa
  have hBridge21 : q11EdgeS003G021082E0AtanShifted.hi = N3.frac (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ad0cd385e87ac2ba
  have hInt22 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) = (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082E0AtanSeries.lo) = q11EdgeS003G021082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) = (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082E0AtanSeries.hi) = q11EdgeS003G021082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_79da6335f30909ac : q11EdgeS003G021082E0AtanPositive.lo = N3.frac (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c14c6658ff4052ca : q11EdgeS003G021082E0AtanPositive.hi = N3.frac (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E0AtanPositive_exact : atanP q11EdgeS003G021082E0AtanMagnitude = q11EdgeS003G021082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082E0AtanMagnitude q11EdgeS003G021082E0AtanReduced q11EdgeS003G021082E0AtanShifted q11EdgeS003G021082E0AtanPositive
    q11EdgeS003G021082E0AtanReduced_exact q11EdgeS003G021082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E0AtanMagnitude = N3.frac (12017173790631039121921) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (12017173790631039121921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10408379254781039121920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082E0AtanShifted.lo = N3.frac (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_30d45691138d94aa
  have hBridge24 : q11EdgeS003G021082E0AtanShifted.hi = N3.frac (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ad0cd385e87ac2ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) - (844263070255177398654277025464058942646949188266120839746718502375237691478509650481920127916014644954417486798097366519084942109411361655110760306473163 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) = (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082E0AtanShifted.hi) = N3.frac (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) - (844263070248963432604995180279662835841040921978174758182191641671115764548550195860172367549140857081657217106222731779330966773806123259519580126676789 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) = (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082E0AtanShifted.lo) = N3.frac (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082E0AtanPositive.lo = N3.frac (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_79da6335f30909ac
  have hBridge46 : q11EdgeS003G021082E0AtanPositive.hi = N3.frac (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c14c6658ff4052ca
  have hInt47 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) = (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082E0AtanShifted.hi) = q11EdgeS003G021082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) = (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082E0AtanShifted.lo) = q11EdgeS003G021082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082E0AtanValue_exact : atanI q11EdgeS003G021082E0AtanArgument = q11EdgeS003G021082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082E0AtanArgument q11EdgeS003G021082E0AtanMagnitude q11EdgeS003G021082E0AtanPositive q11EdgeS003G021082E0AtanValue
    q11EdgeS003G021082E0AtanMagnitude_exact q11EdgeS003G021082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E0AtanArgument = N3.frac (12017173790631039121921) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (12017173790631039121921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12017173790631039121921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082E0AtanPositive.lo = N3.frac (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_79da6335f30909ac
  have hBridge10 : q11EdgeS003G021082E0AtanPositive.hi = N3.frac (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531) (((68187713623046875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c14c6658ff4052ca
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1580782164813 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) ≤ (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4668663503542377888883049764382880592045562508246235509144292150915263911875942464535828321823995212188870399827067987202735200641971236303887040115638272 rfl
  have hInt13 : (9120661890456699294369135411697728096635732612469944438997276888749951865235577838564822344627812613783192319169488933357196863253109236785509553770956597 : Int) * 1099511627776 < ((1580782164813 : Int)+1) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1675204756606046509832361888936494921417005520213632814845765129530989640383328960979633119342276142497960690852623385141957672459340763696112959884361727 rfl
  have hBridge14 : (rdn q11EdgeS003G021082E0AtanPositive.lo) = N3.frac (1580782164813) 1099511627776 := root129_rdn_cert (1580782164813 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1580782164815 : Int)-1) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) < (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5157123204060419510229304090751136590572185570555280452303768838007104810770457304711213370264841101798326278080899669998278501189735230912755377484333055 rfl
  have hInt17 : (9120661890462913260450136598182866325435217937024487398129116589596373133785487579588801372755982758783529896067194924870384994042112932042824198316259531 : Int) * 1099511627776 ≤ (1580782164815 : Int) * ((68187713623046875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1186745056088004888486107562568238922890382457904587871686288442439148741488814120804248070901430252888504812598791702346414371911576769087244622515666944 rfl
  have hBridge18 : (rup q11EdgeS003G021082E0AtanPositive.hi) = N3.frac (1580782164815) 1099511627776 := root129_rup_cert (1580782164815 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082E0AtanValue.lo = N3.frac (1580782164813) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082E0AtanValue.hi = N3.frac (1580782164815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580782164813 : Int) * 1099511627776 = (1580782164813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082E0AtanPositive.lo) = q11EdgeS003G021082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580782164815 : Int) * 1099511627776 = (1580782164815 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082E0AtanPositive.hi) = q11EdgeS003G021082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082E0 : EV := ⟨⟨((152129128001 : Rat) / 1099511627776), ((76064564305 : Rat) / 549755813888)⟩, ⟨((952431168865 : Rat) / 1099511627776), ((952431169123 : Rat) / 1099511627776)⟩, ⟨((1580782164813 : Rat) / 1099511627776), ((1580782164815 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082E0AtU_exact : edge q11EdgeS003G021082E0U q11EdgeS003G021082Y = q11EdgeS003G021082E0 := by
  refine q11Edge082_exact q11EdgeS003G021082E0U q11EdgeS003G021082Y q11EdgeS003G021082E0LogArgument q11EdgeS003G021082E0AtanArgument q11EdgeS003G021082E0LogValue q11EdgeS003G021082E0AtanValue q11EdgeS003G021082E0
    q11EdgeS003G021082E0LogArgument_exact q11EdgeS003G021082E0AtanArgument_exact q11EdgeS003G021082E0LogValue_exact q11EdgeS003G021082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E0U = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (12017173790631039121921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12017173790631039121921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082E0LogValue.lo = N3.frac (952431168865) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G021082E0LogValue.hi = N3.frac (952431169123) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (952431168865 : Int) * (1099511627776 : Int) = (952431168865 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) = N3.frac (952431168865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (952431169123 : Int) * (1099511627776 : Int) = (952431169123 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) = N3.frac (952431169123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082E0AtanValue.lo = N3.frac (1580782164813) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082E0AtanValue.hi = N3.frac (1580782164815) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((952431168865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-147080458911 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) - (1 : Rat)) = N3.frac (-147080458911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12017173790631039121921 : Int) * (-147080458911 : Int) * (5606090692788215424942100971520000 : Int) = (-1767491435939254666332935159888031 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1767491435939254666332935159888031) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1580782164813 : Int) * (8759516707481586601472032768 : Int) = (3973677670500450839134453125 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.lo) = N3.frac (3973677670500450839134453125) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1767491435939254666332935159888031 : Int) * 8759516707481586601472032768 + (3973677670500450839134453125 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (775662273181033870713114840111969 : Int) * 5606090692788215424942100971520000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.lo)) = N3.frac (775662273181033870713114840111969) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((952431169123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-147080458653 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) - (1 : Rat)) = N3.frac (-147080458653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12017173790631039121921 : Int) * (-147080458653 : Int) * (5606090692788215424942100971520000 : Int) = (-1767491432838823828350127066432413 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1767491432838823828350127066432413) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1580782164815 : Int) * (8759516707481586601472032768 : Int) = (3973677670505478322058984375 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.hi) = N3.frac (3973677670505478322058984375) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1767491432838823828350127066432413 : Int) * 8759516707481586601472032768 + (3973677670505478322058984375 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (775662276284682297767622933567587 : Int) * 5606090692788215424942100971520000 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.hi)) = N3.frac (775662276284682297767622933567587) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (152129128001 : Int) * 5606090692788215424942100971520000 ≤ (775662273181033870713114840111969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1317748752987345052500477758930944 rfl
  have hInt80 : (775662273181033870713114840111969 : Int) * 1099511627776 < ((152129128001 : Int)+1) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4288341939800870372441623212589055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.lo))) = N3.frac (152129128001) 1099511627776 := root129_rdn_cert (152129128001 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((152129128610 : Int)-1) * 5606090692788215424942100971520000 < (775662276284682297767622933567587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5312141612876557602055967066816511 rfl
  have hInt84 : (775662276284682297767622933567587 : Int) * 1099511627776 ≤ (152129128610 : Int) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293949079911657822886133904703488 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.hi))) = N3.frac (152129128610) 1099511627776 := root129_rup_cert (152129128610 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082E0.g.lo = N3.frac (152129128001) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (152129128001 : Int) * 1099511627776 = (152129128001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.lo))) = q11EdgeS003G021082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082E0.g.hi = N3.frac (76064564305) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (152129128610 : Int) * 549755813888 = (76064564305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E0AtanValue.hi))) = q11EdgeS003G021082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082E0.l.lo = N3.frac (952431168865) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (952431168865 : Int) * 1099511627776 = (952431168865 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.lo) = q11EdgeS003G021082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082E0.l.hi = N3.frac (952431169123) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (952431169123 : Int) * 1099511627776 = (952431169123 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E0LogValue.hi) = q11EdgeS003G021082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082E0.a.lo = N3.frac (1580782164813) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1580782164813 : Int) * 1099511627776 = (1580782164813 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082E0AtanValue.lo = q11EdgeS003G021082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082E0.a.hi = N3.frac (1580782164815) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1580782164815 : Int) * 1099511627776 = (1580782164815 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082E0AtanValue.hi = q11EdgeS003G021082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082E0_exact : edge (q11EdgeS003G021082X) q11EdgeS003G021082Y = q11EdgeS003G021082E0 := by
  rw [q11EdgeS003G021082E0U_exact]
  exact q11EdgeS003G021082E0AtU_exact

end Li2Lean.P0.Q11Data
end
