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
def q11EdgeS003G021082P02U : Rat := ((9467818899256335799421 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082P02LogArgument : Rat := ((92227814567696270988785042157022803143935241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082P02AtanArgument : Rat := ((9467818899256335799421 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082P02U_exact : q11EdgeS003G021082X - pinnedEdge 2 = q11EdgeS003G021082P02U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (16 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (9467818899256335799421 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 2) = N3.frac (9467818899256335799421) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P02U = N3.frac (9467818899256335799421) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9467818899256335799421 : Int) * 5098709782749406645000 = (9467818899256335799421 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 2) = q11EdgeS003G021082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P02LogArgument_exact : q11EdgeS003G021082P02U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P02LogArgument := by
  have hBridge1 : q11EdgeS003G021082P02U = N3.frac (9467818899256335799421) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9467818899256335799421 : Int) * (9467818899256335799421 : Int) * (25996841448704501507676213099570156025000000 : Int) = (89639594709115454053562542157022803143935241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082P02U * q11EdgeS003G021082P02U) = N3.frac (89639594709115454053562542157022803143935241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02U ^ 2) = (q11EdgeS003G021082P02U * q11EdgeS003G021082P02U) := pow_two q11EdgeS003G021082P02U
  have hBridge8 : (q11EdgeS003G021082P02U ^ 2) = N3.frac (89639594709115454053562542157022803143935241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89639594709115454053562542157022803143935241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (92227814567696270988785042157022803143935241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P02U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (92227814567696270988785042157022803143935241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P02LogArgument = N3.frac (92227814567696270988785042157022803143935241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92227814567696270988785042157022803143935241 : Int) * 25996841448704501507676213099570156025000000 = (92227814567696270988785042157022803143935241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P02U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P02AtanArgument_exact : q11EdgeS003G021082P02U / q11EdgeS003G021082Y = q11EdgeS003G021082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P02U = N3.frac (9467818899256335799421) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9467818899256335799421 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (9467818899256335799421 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P02U / q11EdgeS003G021082Y) = N3.frac (9467818899256335799421) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P02AtanArgument = N3.frac (9467818899256335799421) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9467818899256335799421 : Int) * 1608794535850000000000 = (9467818899256335799421 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P02U / q11EdgeS003G021082Y) = q11EdgeS003G021082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P02LogK : Int := 2
def q11EdgeS003G021082P02LogDown : Rat := ((487585937707 : Rat) / 549755813888)
def q11EdgeS003G021082P02LogUp : Rat := ((975171875415 : Rat) / 1099511627776)
def q11EdgeS003G021082P02LogY : Rat := ((-62169876181 : Rat) / 1037341751595)
theorem q11EdgeS003G021082P02LogK_exact : logRed q11EdgeS003G021082P02LogArgument = q11EdgeS003G021082P02LogK := by
  have hBridge1 : q11EdgeS003G021082P02LogArgument = N3.frac (92227814567696270988785042157022803143935241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8400712754407394916513005840212956085541639 : Int) * 92227814567696270988785042157022803143935241 + (29802827381115397803410128232454914692377497 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P02LogArgument.num = (92227814567696270988785042157022803143935241 : Int) ∧ q11EdgeS003G021082P02LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (-8400712754407394916513005840212956085541639) (29802827381115397803410128232454914692377497) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 92227814567696270988785042157022803143935241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92227814567696270988785042157022803143935241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92227814567696270988785042157022803143935241 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (92227814567696270988785042157022803143935241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (92227814567696270988785042157022803143935241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P02LogArgument / pow2z (2 : Int)) = N3.frac (92227814567696270988785042157022803143935241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (103987365794818006030704852398280624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103987365794818006030704852398280624099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (92227814567696270988785042157022803143935241 : Int) * 3 ≤ (4 : Int) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139266019476183211156464283122054086968194277 rfl
  have hBridge42 : (q11EdgeS003G021082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (103987365794818006030704852398280624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103987365794818006030704852398280624099999999 rfl
  have hInt45 : (2 : Int) * 103987365794818006030704852398280624100000000 ≤ (92227814567696270988785042157022803143935241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68708712113452800904945421674507161231805723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92227814567696270988785042157022803143935241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G021082P02LogDown_exact : rdn (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK) = q11EdgeS003G021082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogArgument = N3.frac (92227814567696270988785042157022803143935241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92227814567696270988785042157022803143935241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (92227814567696270988785042157022803143935241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK) = N3.frac (92227814567696270988785042157022803143935241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103987365794818006030704852398280624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (975171875414 : Int) * 103987365794818006030704852398280624100000000 ≤ (92227814567696270988785042157022803143935241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56502997465833761087552602083281376840854016 rfl
  have hInt18 : (92227814567696270988785042157022803143935241 : Int) * 1099511627776 < ((975171875414 : Int)+1) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47484368328984244943152250314999247259145983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK)) = N3.frac (975171875414) 1099511627776 := root129_rdn_cert (975171875414 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P02LogDown = N3.frac (487585937707) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975171875414 : Int) * 549755813888 = (487585937707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK)) = q11EdgeS003G021082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P02LogUp_exact : rup (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK) = q11EdgeS003G021082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogArgument = N3.frac (92227814567696270988785042157022803143935241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92227814567696270988785042157022803143935241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (92227814567696270988785042157022803143935241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK) = N3.frac (92227814567696270988785042157022803143935241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103987365794818006030704852398280624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((975171875415 : Int)-1) * 103987365794818006030704852398280624100000000 < (92227814567696270988785042157022803143935241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56502997465833761087552602083281376840854015 rfl
  have hInt18 : (92227814567696270988785042157022803143935241 : Int) * 1099511627776 ≤ (975171875415 : Int) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47484368328984244943152250314999247259145984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK)) = N3.frac (975171875415) 1099511627776 := root129_rup_cert (975171875415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P02LogUp = N3.frac (975171875415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975171875415 : Int) * 1099511627776 = (975171875415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P02LogArgument / pow2z q11EdgeS003G021082P02LogK)) = q11EdgeS003G021082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P02LogY_exact : logCoordinate q11EdgeS003G021082P02LogDown = q11EdgeS003G021082P02LogY := by
  have hBridge1 : q11EdgeS003G021082P02LogDown = N3.frac (487585937707) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((487585937707 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-62169876181 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P02LogDown - (1 : Rat)) = N3.frac (-62169876181) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((487585937707 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1037341751595 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P02LogDown + (1 : Rat)) = N3.frac (1037341751595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62169876181 : Int) * 549755813888 * (1037341751595 : Int) = (-62169876181 : Int) * 549755813888 * (1037341751595 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P02LogDown - (1 : Rat)) / (q11EdgeS003G021082P02LogDown + (1 : Rat))) = N3.frac (-62169876181) (1037341751595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P02LogDown = ((q11EdgeS003G021082P02LogDown - (1 : Rat)) / (q11EdgeS003G021082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P02LogDown = N3.frac (-62169876181) (1037341751595) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt23 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62169876181 : Int) * 1037341751595 = (-62169876181 : Int) * 1037341751595 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P02LogDown = q11EdgeS003G021082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P02LogH0 : Rat := ((5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092 : Rat) / 5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625)
def q11EdgeS003G021082P02LogH1 : Rat := ((1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747 : Rat) / 4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625)
def q11EdgeS003G021082P02LogH2 : Rat := ((916111817296753369507085355610889741890998208385128108865241242940384352 : Rat) / 4568804537721819323272885804982895020140643503547671171232930833410890625)
def q11EdgeS003G021082P02LogH3 : Rat := ((4257689561238117115822407582323820849504144402349 : Rat) / 29720554133367616762293922052059889534015497149375)
def q11EdgeS003G021082P02LogH4 : Rat := ((439690475820861384288412 : Rat) / 3945619001874669845161425)
def q11EdgeS003G021082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P02LogP1 : Rat := ((3865093504360871144761 : Rat) / 1076077909602182685044025)
def q11EdgeS003G021082P02LogP2 : Rat := ((14938947797452599450923797448209114617747121 : Rat) / 1157943667533803250478983976054281410416188200625)
def q11EdgeS003G021082P02LogP3 : Rat := ((57740430093920185078871075439574896166758354293222646482081983081 : Rat) / 1246037601196859815438059764995335005492902773694819410336253863657515625)
def q11EdgeS003G021082P02LogP4 : Rat := ((223172161295013872349807793270572071763022799979361160211839200701649940533093503788641 : Rat) / 1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625)
def q11EdgeS003G021082P02LogP5 : Rat := ((862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801 : Rat) / 1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625)
def q11EdgeS003G021082P02LogP6 : Rat := ((3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561 : Rat) / 1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625)
theorem q11EdgeS003G021082P02LogH6_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 6 0 = q11EdgeS003G021082P02LogH6 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P02LogH5_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 5 1 = q11EdgeS003G021082P02LogH5 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3865093504360871144761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1076077909602182685044025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH6)) = q11EdgeS003G021082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 5 0 q11EdgeS003G021082P02LogH6 q11EdgeS003G021082P02LogH5 q11EdgeS003G021082P02LogH6_exact hBridge32
theorem q11EdgeS003G021082P02LogH4_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 4 2 = q11EdgeS003G021082P02LogH4 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH4 = N3.frac (439690475820861384288412) (3945619001874669845161425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11836857005624009535484275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3865093504360871144761 : Int) * (1 : Int) * (11836857005624009535484275 : Int) = (3865093504360871144761 : Int) * 1076077909602182685044025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH5) = N3.frac (3865093504360871144761) (11836857005624009535484275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11836857005624009535484275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3945619001874669845161425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11836857005624009535484275 + (3865093504360871144761 : Int) * 9) * (3945619001874669845161425 : Int) = (439690475820861384288412 : Int) * 9 * 11836857005624009535484275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH5)) = N3.frac (439690475820861384288412) (3945619001874669845161425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3945619001874669845161425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3945619001874669845161425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (439690475820861384288412 : Int) * 3945619001874669845161425 = (439690475820861384288412 : Int) * 3945619001874669845161425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH5)) = q11EdgeS003G021082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 4 1 q11EdgeS003G021082P02LogH5 q11EdgeS003G021082P02LogH4 q11EdgeS003G021082P02LogH5_exact hBridge32
theorem q11EdgeS003G021082P02LogH3_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 3 3 = q11EdgeS003G021082P02LogH3 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH3 = N3.frac (4257689561238117115822407582323820849504144402349) (29720554133367616762293922052059889534015497149375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P02LogH4 = N3.frac (439690475820861384288412) (3945619001874669845161425) := rfl
  have hInt19 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3945619001874669845161425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4245793447623945251756274578865698504859356735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3865093504360871144761 : Int) * (439690475820861384288412 : Int) * (4245793447623945251756274578865698504859356735625 : Int) = (1699444802024552009447571922588906377826809532 : Int) * 1076077909602182685044025 * 3945619001874669845161425 := rfl
  have hBridge23 : ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH4) = N3.frac (1699444802024552009447571922588906377826809532) (4245793447623945251756274578865698504859356735625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4245793447623945251756274578865698504859356735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29720554133367616762293922052059889534015497149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4245793447623945251756274578865698504859356735625 + (1699444802024552009447571922588906377826809532 : Int) * 7) * (29720554133367616762293922052059889534015497149375 : Int) = (4257689561238117115822407582323820849504144402349 : Int) * 7 * 4245793447623945251756274578865698504859356735625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH4)) = N3.frac (4257689561238117115822407582323820849504144402349) (29720554133367616762293922052059889534015497149375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29720554133367616762293922052059889534015497149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29720554133367616762293922052059889534015497149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4257689561238117115822407582323820849504144402349 : Int) * 29720554133367616762293922052059889534015497149375 = (4257689561238117115822407582323820849504144402349 : Int) * 29720554133367616762293922052059889534015497149375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH4)) = q11EdgeS003G021082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 3 2 q11EdgeS003G021082P02LogH4 q11EdgeS003G021082P02LogH3 q11EdgeS003G021082P02LogH4_exact hBridge32
theorem q11EdgeS003G021082P02LogH2_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 2 4 = q11EdgeS003G021082P02LogH2 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH2 = N3.frac (916111817296753369507085355610889741890998208385128108865241242940384352) (4568804537721819323272885804982895020140643503547671171232930833410890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P02LogH3 = N3.frac (4257689561238117115822407582323820849504144402349) (29720554133367616762293922052059889534015497149375) := rfl
  have hInt19 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29720554133367616762293922052059889534015497149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3865093504360871144761 : Int) * (4257689561238117115822407582323820849504144402349 : Int) * (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) = (2350909752389504852508194614310737862869507675593874618655076258206227 : Int) * 1076077909602182685044025 * 29720554133367616762293922052059889534015497149375 := rfl
  have hBridge23 : ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH3) = N3.frac (2350909752389504852508194614310737862869507675593874618655076258206227) (4568804537721819323272885804982895020140643503547671171232930833410890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4568804537721819323272885804982895020140643503547671171232930833410890625 + (2350909752389504852508194614310737862869507675593874618655076258206227 : Int) * 5) * (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) = (916111817296753369507085355610889741890998208385128108865241242940384352 : Int) * 5 * 4568804537721819323272885804982895020140643503547671171232930833410890625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH3)) = N3.frac (916111817296753369507085355610889741890998208385128108865241242940384352) (4568804537721819323272885804982895020140643503547671171232930833410890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (916111817296753369507085355610889741890998208385128108865241242940384352 : Int) * 4568804537721819323272885804982895020140643503547671171232930833410890625 = (916111817296753369507085355610889741890998208385128108865241242940384352 : Int) * 4568804537721819323272885804982895020140643503547671171232930833410890625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH3)) = q11EdgeS003G021082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 2 3 q11EdgeS003G021082P02LogH3 q11EdgeS003G021082P02LogH2 q11EdgeS003G021082P02LogH3_exact hBridge32
theorem q11EdgeS003G021082P02LogH1_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 1 5 = q11EdgeS003G021082P02LogH1 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH1 = N3.frac (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747) (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P02LogH2 = N3.frac (916111817296753369507085355610889741890998208385128108865241242940384352) (4568804537721819323272885804982895020140643503547671171232930833410890625) := rfl
  have hInt19 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4568804537721819323272885804982895020140643503547671171232930833410890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3865093504360871144761 : Int) * (916111817296753369507085355610889741890998208385128108865241242940384352 : Int) * (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) = (3540857834301914609008906758847885815622974406938953324123789949295604058200776418783571179872 : Int) * 1076077909602182685044025 * 4568804537721819323272885804982895020140643503547671171232930833410890625 := rfl
  have hBridge23 : ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH2) = N3.frac (3540857834301914609008906758847885815622974406938953324123789949295604058200776418783571179872) (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 + (3540857834301914609008906758847885815622974406938953324123789949295604058200776418783571179872 : Int) * 3) * (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) = (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747 : Int) * 3 * 4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH2)) = N3.frac (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747) (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747 : Int) * 4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 = (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747 : Int) * 4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH2)) = q11EdgeS003G021082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 1 4 q11EdgeS003G021082P02LogH2 q11EdgeS003G021082P02LogH1 q11EdgeS003G021082P02LogH2_exact hBridge32
theorem q11EdgeS003G021082P02LogH0_exact : hsum (q11EdgeS003G021082P02LogY ^ 2) 0 6 = q11EdgeS003G021082P02LogH0 := by
  have hBridge1 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt2 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge6 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge8 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P02LogH0 = N3.frac (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092) (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P02LogH1 = N3.frac (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747) (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625) := rfl
  have hInt19 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3865093504360871144761 : Int) * (1642337403278522562952319758881623856312133456766207557196040004880044202249497686333697766101747 : Int) * (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) = (6347787629380718039589370713601581991251587518242100652311552099691851485204409272461462053463636150654813860291997467 : Int) * 1076077909602182685044025 * 4916389636332661945029932556368327911489531447077805811615748644792245794573890729744742584765625 := rfl
  have hBridge23 : ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH1) = N3.frac (6347787629380718039589370713601581991251587518242100652311552099691851485204409272461462053463636150654813860291997467) (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 + (6347787629380718039589370713601581991251587518242100652311552099691851485204409272461462053463636150654813860291997467 : Int) * 1) * (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) = (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092 : Int) * 1 * 5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH1)) = N3.frac (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092) (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092 : Int) * 5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 = (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092 : Int) * 5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P02LogY ^ 2) * q11EdgeS003G021082P02LogH1)) = q11EdgeS003G021082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 0 5 q11EdgeS003G021082P02LogH1 q11EdgeS003G021082P02LogH0 q11EdgeS003G021082P02LogH1_exact hBridge32
theorem q11EdgeS003G021082P02LogP0_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P02LogP0 := by
  have hBridge1 : q11EdgeS003G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P02LogP1_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P02LogP1 := by
  have hBridge1 : q11EdgeS003G021082P02LogP1 = N3.frac (3865093504360871144761) (1076077909602182685044025) := rfl
  have hBridge2 : q11EdgeS003G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt4 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge8 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge10 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3865093504360871144761 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1 * 1076077909602182685044025 := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogP0 * (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3865093504360871144761 : Int) * 1076077909602182685044025 = (3865093504360871144761 : Int) * 1076077909602182685044025 := rfl
  have hBridge19 : (q11EdgeS003G021082P02LogP0 * (q11EdgeS003G021082P02LogY ^ 2)) = q11EdgeS003G021082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 0 q11EdgeS003G021082P02LogP0 q11EdgeS003G021082P02LogP1 q11EdgeS003G021082P02LogP0_exact hBridge19
theorem q11EdgeS003G021082P02LogP2_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P02LogP2 := by
  have hBridge1 : q11EdgeS003G021082P02LogP2 = N3.frac (14938947797452599450923797448209114617747121) (1157943667533803250478983976054281410416188200625) := rfl
  have hBridge2 : q11EdgeS003G021082P02LogP1 = N3.frac (3865093504360871144761) (1076077909602182685044025) := rfl
  have hBridge3 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt4 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge8 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge10 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge9.trans hBridge8
  have hInt11 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1157943667533803250478983976054281410416188200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3865093504360871144761 : Int) * (3865093504360871144761 : Int) * (1157943667533803250478983976054281410416188200625 : Int) = (14938947797452599450923797448209114617747121 : Int) * 1076077909602182685044025 * 1076077909602182685044025 := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogP1 * (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (14938947797452599450923797448209114617747121) (1157943667533803250478983976054281410416188200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1157943667533803250478983976054281410416188200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1157943667533803250478983976054281410416188200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14938947797452599450923797448209114617747121 : Int) * 1157943667533803250478983976054281410416188200625 = (14938947797452599450923797448209114617747121 : Int) * 1157943667533803250478983976054281410416188200625 := rfl
  have hBridge19 : (q11EdgeS003G021082P02LogP1 * (q11EdgeS003G021082P02LogY ^ 2)) = q11EdgeS003G021082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 1 q11EdgeS003G021082P02LogP1 q11EdgeS003G021082P02LogP2 q11EdgeS003G021082P02LogP1_exact hBridge19
theorem q11EdgeS003G021082P02LogP3_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P02LogP3 := by
  have hBridge1 : q11EdgeS003G021082P02LogP3 = N3.frac (57740430093920185078871075439574896166758354293222646482081983081) (1246037601196859815438059764995335005492902773694819410336253863657515625) := rfl
  have hBridge2 : q11EdgeS003G021082P02LogP2 = N3.frac (14938947797452599450923797448209114617747121) (1157943667533803250478983976054281410416188200625) := rfl
  have hBridge3 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt4 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge8 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge10 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge9.trans hBridge8
  have hInt11 : (1157943667533803250478983976054281410416188200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246037601196859815438059764995335005492902773694819410336253863657515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14938947797452599450923797448209114617747121 : Int) * (3865093504360871144761 : Int) * (1246037601196859815438059764995335005492902773694819410336253863657515625 : Int) = (57740430093920185078871075439574896166758354293222646482081983081 : Int) * 1157943667533803250478983976054281410416188200625 * 1076077909602182685044025 := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogP2 * (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (57740430093920185078871075439574896166758354293222646482081983081) (1246037601196859815438059764995335005492902773694819410336253863657515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246037601196859815438059764995335005492902773694819410336253863657515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246037601196859815438059764995335005492902773694819410336253863657515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57740430093920185078871075439574896166758354293222646482081983081 : Int) * 1246037601196859815438059764995335005492902773694819410336253863657515625 = (57740430093920185078871075439574896166758354293222646482081983081 : Int) * 1246037601196859815438059764995335005492902773694819410336253863657515625 := rfl
  have hBridge19 : (q11EdgeS003G021082P02LogP2 * (q11EdgeS003G021082P02LogY ^ 2)) = q11EdgeS003G021082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 2 q11EdgeS003G021082P02LogP2 q11EdgeS003G021082P02LogP3 q11EdgeS003G021082P02LogP2_exact hBridge19
theorem q11EdgeS003G021082P02LogP4_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P02LogP4 := by
  have hBridge1 : q11EdgeS003G021082P02LogP4 = N3.frac (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641) (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625) := rfl
  have hBridge2 : q11EdgeS003G021082P02LogP3 = N3.frac (57740430093920185078871075439574896166758354293222646482081983081) (1246037601196859815438059764995335005492902773694819410336253863657515625) := rfl
  have hBridge3 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt4 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge8 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge10 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge9.trans hBridge8
  have hInt11 : (1246037601196859815438059764995335005492902773694819410336253863657515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57740430093920185078871075439574896166758354293222646482081983081 : Int) * (3865093504360871144761 : Int) * (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 : Int) = (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641 : Int) * 1246037601196859815438059764995335005492902773694819410336253863657515625 * 1076077909602182685044025 := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogP3 * (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641) (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641 : Int) * 1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 = (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641 : Int) * 1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 := rfl
  have hBridge19 : (q11EdgeS003G021082P02LogP3 * (q11EdgeS003G021082P02LogY ^ 2)) = q11EdgeS003G021082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 3 q11EdgeS003G021082P02LogP3 q11EdgeS003G021082P02LogP4 q11EdgeS003G021082P02LogP3_exact hBridge19
theorem q11EdgeS003G021082P02LogP5_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P02LogP5 := by
  have hBridge1 : q11EdgeS003G021082P02LogP5 = N3.frac (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801) (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625) := rfl
  have hBridge2 : q11EdgeS003G021082P02LogP4 = N3.frac (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641) (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625) := rfl
  have hBridge3 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt4 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge8 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge10 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge9.trans hBridge8
  have hInt11 : (1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223172161295013872349807793270572071763022799979361160211839200701649940533093503788641 : Int) * (3865093504360871144761 : Int) * (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 : Int) = (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801 : Int) * 1340833537181635075917254333554998521315326758293947039531567812216067034883788380839475250390625 * 1076077909602182685044025 := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogP4 * (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801) (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801 : Int) * 1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 = (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801 : Int) * 1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 := rfl
  have hBridge19 : (q11EdgeS003G021082P02LogP4 * (q11EdgeS003G021082P02LogY ^ 2)) = q11EdgeS003G021082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 4 q11EdgeS003G021082P02LogP4 q11EdgeS003G021082P02LogP5 q11EdgeS003G021082P02LogP4_exact hBridge19
theorem q11EdgeS003G021082P02LogP6_exact : (q11EdgeS003G021082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P02LogP6 := by
  have hBridge1 : q11EdgeS003G021082P02LogP6 = N3.frac (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561) (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625) := rfl
  have hBridge2 : q11EdgeS003G021082P02LogP5 = N3.frac (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801) (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625) := rfl
  have hBridge3 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hInt4 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge8 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge10 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge9.trans hBridge8
  have hInt11 : (1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (862581270975534738934445509774913692330951827354597635742978547583606964858905646979740745404923368258459801 : Int) * (3865093504360871144761 : Int) * (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 : Int) = (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561 : Int) * 1442841349814914365311209839453503881940380474488150946518572138907981736936801378991358893454071726940856759226572265625 * 1076077909602182685044025 := rfl
  have hBridge15 : (q11EdgeS003G021082P02LogP5 * (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561) (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561 : Int) * 1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 = (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561 : Int) * 1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 := rfl
  have hBridge19 : (q11EdgeS003G021082P02LogP5 * (q11EdgeS003G021082P02LogY ^ 2)) = q11EdgeS003G021082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02LogY ^ 2) 5 q11EdgeS003G021082P02LogP5 q11EdgeS003G021082P02LogP6 q11EdgeS003G021082P02LogP5_exact hBridge19
def q11EdgeS003G021082P02LogPositive : QI := ⟨((348074241427 : Rat) / 274877906944), ((696148482855 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082P02LogPositive_exact : logPos q11EdgeS003G021082P02LogArgument q11EdgeS003G021082P02LogK = q11EdgeS003G021082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P02LogArgument q11EdgeS003G021082P02LogK q11EdgeS003G021082P02LogDown q11EdgeS003G021082P02LogUp q11EdgeS003G021082P02LogY q11EdgeS003G021082P02LogH0 q11EdgeS003G021082P02LogP6 q11EdgeS003G021082P02LogPositive
    q11EdgeS003G021082P02LogDown_exact q11EdgeS003G021082P02LogUp_exact q11EdgeS003G021082P02LogY_exact q11EdgeS003G021082P02LogH0_exact q11EdgeS003G021082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P02LogDown = N3.frac (487585937707) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G021082P02LogUp = N3.frac (975171875415) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082P02LogY = N3.frac (-62169876181) (1037341751595) := rfl
  have hBridge7 : q11EdgeS003G021082P02LogH0 = N3.frac (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092) (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625) := rfl
  have hBridge8 : q11EdgeS003G021082P02LogP6 = N3.frac (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561) (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (487585937707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487585937706 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1037341751595 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037341751594 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62169876181 : Int) * 1 < (0 : Int) * 1037341751595 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62169876180 rfl
  have hBridge16 : q11EdgeS003G021082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082P02LogY) = N3.frac (62169876181) (1037341751595) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62169876181) (1037341751595))
  have hInt18 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62169876181 : Int) * (5296766070284066724180692115376449149105979993974795571220409394762291553586809465574110738051726634933796264357723638092 : Int) * (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) = (-329299290749282371739455907483836809803361583072076166697560019132500815814314070909581246663858370067093902887400022071196495086652 : Int) * 1037341751595 * 5290418282654686006141102744662847567114728406456553470568097842662599702101605056301649275998262998783141450497431640625 := rfl
  have hBridge22 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0) = N3.frac (-329299290749282371739455907483836809803361583072076166697560019132500815814314070909581246663858370067093902887400022071196495086652) (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-329299290749282371739455907483836809803361583072076166697560019132500815814314070909581246663858370067093902887400022071196495086652 : Int) * (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) = (-658598581498564743478911814967673619606723166144152333395120038265001631628628141819162493327716740134187805774800044142392990173304 : Int) * 1 * 5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) = N3.frac (-658598581498564743478911814967673619606723166144152333395120038265001631628628141819162493327716740134187805774800044142392990173304) (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1610586869472108933346327034692824254611378799882657354385571662981454613207533019762623716131087777380148500020012367576528746280065459804096942088623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62169876181 : Int) * (3333957267430883753088200786136384042836265845636628758854143080963866935999673848456439154339953545242842916279143063309570252561 : Int) * (1610586869472108933346327034692824254611378799882657354385571662981454613207533019762623716131087777380148500020012367576528746280065459804096942088623046875 : Int) = (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * 1037341751595 * 1552609703596424665362239294273128966655143397118359148257349924950944549287422841748328632817973062431432520133193808081169607210545547119140625 := rfl
  have hBridge32 : ((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) = N3.frac (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541) (1610586869472108933346327034692824254611378799882657354385571662981454613207533019762623716131087777380148500020012367576528746280065459804096942088623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1037341751595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62169876181 : Int) * (-62169876181 : Int) * (1076077909602182685044025 : Int) = (3865093504360871144761 : Int) * 1037341751595 * 1037341751595 := rfl
  have hBridge37 : (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) = N3.frac (3865093504360871144761) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082P02LogY ^ 2) = (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogY) := pow_two q11EdgeS003G021082P02LogY
  have hBridge39 : (q11EdgeS003G021082P02LogY ^ 2) = N3.frac (3865093504360871144761) (1076077909602182685044025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1076077909602182685044025 - (3865093504360871144761 : Int) * 1) * (1076077909602182685044025 : Int) = (1072212816097821813899264 : Int) * 1 * 1076077909602182685044025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2)) = N3.frac (1072212816097821813899264) (1076077909602182685044025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1610586869472108933346327034692824254611378799882657354385571662981454613207533019762623716131087777380148500020012367576528746280065459804096942088623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1076077909602182685044025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1604801908372306302729526305581972001843348934133032163856758000640990095464249936005245058734656784944794635860040945195387023713372282488566579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1072212816097821813899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * 1076077909602182685044025 * (1604801908372306302729526305581972001843348934133032163856758000640990095464249936005245058734656784944794635860040945195387023713372282488566579200000000000 : Int) = (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * 1610586869472108933346327034692824254611378799882657354385571662981454613207533019762623716131087777380148500020012367576528746280065459804096942088623046875 * (1072212816097821813899264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))) = N3.frac (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541) (1604801908372306302729526305581972001843348934133032163856758000640990095464249936005245058734656784944794635860040945195387023713372282488566579200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1604801908372306302729526305581972001843348934133032163856758000640990095464249936005245058734656784944794635860040945195387023713372282488566579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) = (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * 1 * 1604801908372306302729526305581972001843348934133032163856758000640990095464249936005245058734656784944794635860040945195387023713372282488566579200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2)))) = N3.frac (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541) (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G021082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G021082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((975171875415 : Int) * 549755813888 - (487585937707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G021082P02LogUp - q11EdgeS003G021082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (975171875414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (487585937707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (975171875414 : Int) = (1 : Int) * 1099511627776 * (487585937707 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082P02LogUp - q11EdgeS003G021082P02LogDown) / q11EdgeS003G021082P02LogDown) = N3.frac (1) (975171875414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (160480190837230630272952630558197200184334893413303216385675800064099009546424993600524505873465678494479463586004094519538702371337228248856657920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-658598581498564743478911814967673619606723166144152333395120038265001631628628141819162493327716740134187805774800044142392990173304 : Int) * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 - (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * 5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875) * (160480190837230630272952630558197200184334893413303216385675800064099009546424993600524505873465678494479463586004094519538702371337228248856657920000000000 : Int) = (-19258850174907502675365198020262272446908830580657359683130281346598117930440204829956215244631758275572477317949175940912024464412985999577316754799758497 : Int) * 5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) = N3.frac (-19258850174907502675365198020262272446908830580657359683130281346598117930440204829956215244631758275572477317949175940912024464412985999577316754799758497) (160480190837230630272952630558197200184334893413303216385675800064099009546424993600524505873465678494479463586004094519538702371337228248856657920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (160480190837230630272952630558197200184334893413303216385675800064099009546424993600524505873465678494479463586004094519538702371337228248856657920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19258850174907502675365198020262272446908830580657359683130281346598117930440204829956215244631758275572477317949175940912024464412985999577316754799758497 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 160480190837230630272952630558197200184334893413303216385675800064099009546424993600524505873465678494479463586004094519538702371337228248856657920000000000) * (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 : Int) = (9922555344442834878836861395160494809795568060314795938452892314306008692990079034623015626230296100806408231279099958811810675167698461069117987102537182323723011 : Int) * 160480190837230630272952630558197200184334893413303216385675800064099009546424993600524505873465678494479463586004094519538702371337228248856657920000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogK : Rat) * L2.lo)) = N3.frac (9922555344442834878836861395160494809795568060314795938452892314306008692990079034623015626230296100806408231279099958811810675167698461069117987102537182323723011) (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-658598581498564743478911814967673619606723166144152333395120038265001631628628141819162493327716740134187805774800044142392990173304 : Int) * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 + (207271710508923146904898019246165857322194847679628469056225782782381465546059574614920580197475260689039525681507273478741026674038268149541 : Int) * 5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875) * (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) = (-96294250874537098833404972255017552438505660571572154025956047476052477200635459386849984104009561536701991639224501625508759307517972515833235697462493403 : Int) * 5487971767999223788145146447873420332991276685476344284425886895834961893574404191764861452651401731335181305815654722134712060546875 * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) = N3.frac (-96294250874537098833404972255017552438505660571572154025956047476052477200635459386849984104009561536701991639224501625508759307517972515833235697462493403) (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975171875414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-96294250874537098833404972255017552438505660571572154025956047476052477200635459386849984104009561536701991639224501625508759307517972515833235697462493403 : Int) * 975171875414 + (1 : Int) * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000) * (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) = (-96294250873714268546338396004016465491779950291035986582730162028491899815207463926906130772938187836241465457127894831406924428574674574663469297462493403 : Int) * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 * 975171875414 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogUp - q11EdgeS003G021082P02LogDown) / q11EdgeS003G021082P02LogDown)) = N3.frac (-96294250873714268546338396004016465491779950291035986582730162028491899815207463926906130772938187836241465457127894831406924428574674574663469297462493403) (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-96294250873714268546338396004016465491779950291035986582730162028491899815207463926906130772938187836241465457127894831406924428574674574663469297462493403 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000) * (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 : Int) = (9922555344450874379150263699903338589536717756778006718089265299058271603154632923524538434293624748048851260491528100004173883462134949041954915815912879242556669 : Int) * 802400954186153151364763152790986000921674467066516081928379000320495047732124968002622529367328392472397317930020472597693511856686141244283289600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogUp - q11EdgeS003G021082P02LogDown) / q11EdgeS003G021082P02LogDown)) + ((q11EdgeS003G021082P02LogK : Rat) * L2.hi)) = N3.frac (9922555344450874379150263699903338589536717756778006718089265299058271603154632923524538434293624748048851260491528100004173883462134949041954915815912879242556669) (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1392296965708 : Int) * 7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 ≤ (9922555344442834878836861395160494809795568060314795938452892314306008692990079034623015626230296100806408231279099958811810675167698461069117987102537182323723011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3046049482739417657741651689949431896219386729804394273116632132536050278825219954385757216423080522475544983645959942114288907679679813548799156321182005157953536 rfl
  have hInt115 : (9922555344442834878836861395160494809795568060314795938452892314306008692990079034623015626230296100806408231279099958811810675167698461069117987102537182323723011 : Int) * 1099511627776 < ((1392296965708 : Int)+1) * 7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4789897335484734211054863474025040769031340487642051839465194042468784171683812936264853421929735810262710074264396235597561794045770784539904843678817994842046463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogK : Rat) * L2.lo))) = N3.frac (1392296965708) 1099511627776 := root129_rdn_cert (1392296965708 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1392296965710 : Int)-1) * 7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 < (9922555344450874379150263699903338589536717756778006718089265299058271603154632923524538434293624748048851260491528100004173883462134949041954915815912879242556669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4049626740609896025499305876442873918921853929736442002167026412070718231300590322636045600460892954038474737580832456432045781616807177708281019386405064114438143 rfl
  have hInt119 : (9922555344450874379150263699903338589536717756778006718089265299058271603154632923524538434293624748048851260491528100004173883462134949041954915815912879242556669 : Int) * 1099511627776 ≤ (1392296965710 : Int) * 7835946818224151868796515163974472665250727217446446112581826175004834450509032890650610638352816332738255057910356177711850701725450598088704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3786320077614255843297209287531598746328873287710004110414799762934116219208442568014565037891923378699780320329523721279804920108643420380422980613594935885561856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogUp - q11EdgeS003G021082P02LogDown) / q11EdgeS003G021082P02LogDown)) + ((q11EdgeS003G021082P02LogK : Rat) * L2.hi))) = N3.frac (1392296965710) 1099511627776 := root129_rup_cert (1392296965710 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082P02LogPositive.lo = N3.frac (348074241427) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G021082P02LogPositive.hi = N3.frac (696148482855) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1392296965708 : Int) * 274877906944 = (348074241427 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogK : Rat) * L2.lo))) = q11EdgeS003G021082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1392296965710 : Int) * 549755813888 = (696148482855 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082P02LogY * q11EdgeS003G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P02LogY) * q11EdgeS003G021082P02LogP6) / ((1 : Rat) - (q11EdgeS003G021082P02LogY ^ 2))))) + ((q11EdgeS003G021082P02LogUp - q11EdgeS003G021082P02LogDown) / q11EdgeS003G021082P02LogDown)) + ((q11EdgeS003G021082P02LogK : Rat) * L2.hi))) = q11EdgeS003G021082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082P02LogValue : QI := ⟨((348074241427 : Rat) / 274877906944), ((696148482855 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082P02LogValue_exact : logI q11EdgeS003G021082P02LogArgument = q11EdgeS003G021082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P02LogArgument q11EdgeS003G021082P02LogK q11EdgeS003G021082P02LogPositive q11EdgeS003G021082P02LogValue q11EdgeS003G021082P02LogK_exact q11EdgeS003G021082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P02LogArgument = N3.frac (92227814567696270988785042157022803143935241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (92227814567696270988785042157022803143935241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92227814567696270988785042157022803143935240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P02LogPositive.lo = N3.frac (348074241427) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G021082P02LogPositive.hi = N3.frac (696148482855) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082P02LogValue.lo = N3.frac (348074241427) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G021082P02LogValue.hi = N3.frac (696148482855) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (348074241427 : Int) * 274877906944 = (348074241427 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G021082P02LogPositive.lo = q11EdgeS003G021082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (696148482855 : Int) * 549755813888 = (696148482855 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082P02LogPositive.hi = q11EdgeS003G021082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P02AtanMagnitude : Rat := ((9467818899256335799421 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082P02AtanReduced : Rat := ((1608794535850000000000 : Rat) / 9467818899256335799421)
def q11EdgeS003G021082P02AtanRatio : Rat := ((-178390632697431517613 : Rat) / 2322357066639726070452)
def q11EdgeS003G021082P02AtanDown : Rat := ((-42229202769 : Rat) / 549755813888)
def q11EdgeS003G021082P02AtanUp : Rat := ((-84458405537 : Rat) / 1099511627776)
def q11EdgeS003G021082P02AtanIndex : Nat := 1
theorem q11EdgeS003G021082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P02AtanArgument = q11EdgeS003G021082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P02AtanArgument = N3.frac (9467818899256335799421) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (9467818899256335799421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9467818899256335799421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P02AtanMagnitude = N3.frac (9467818899256335799421) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9467818899256335799421 : Int) * 1608794535850000000000 = (9467818899256335799421 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P02AtanArgument = q11EdgeS003G021082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P02AtanMagnitude = q11EdgeS003G021082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P02AtanMagnitude = N3.frac (9467818899256335799421) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (9467818899256335799421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7859024363406335799420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (9467818899256335799421 : Int) = (1608794535850000000000 : Int) * 1 * (9467818899256335799421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P02AtanMagnitude) = N3.frac (1608794535850000000000) (9467818899256335799421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P02AtanReduced = N3.frac (1608794535850000000000) (9467818899256335799421) := rfl
  have hInt14 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 9467818899256335799421 = (1608794535850000000000 : Int) * 9467818899256335799421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P02AtanMagnitude) = q11EdgeS003G021082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P02AtanIndex_exact : atIdx q11EdgeS003G021082P02AtanReduced = q11EdgeS003G021082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P02AtanReduced = N3.frac (1608794535850000000000) (9467818899256335799421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9467818899256335799421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9467818899256335799420 rfl
  have hInt12 : (1 : Int) * 9467818899256335799421 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3402537387543664200579 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9467818899256335799421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9467818899256335799420 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1608794535850000000000 : Int) * 8 < (3 : Int) * 9467818899256335799421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15533100410969007398262 rfl
  have hBridge25 : q11EdgeS003G021082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P02AtanIndex]
theorem q11EdgeS003G021082P02AtanRatio_exact : (q11EdgeS003G021082P02AtanReduced - (q11EdgeS003G021082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P02AtanReduced * ((q11EdgeS003G021082P02AtanIndex : Rat) / 4)) = q11EdgeS003G021082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P02AtanReduced = N3.frac (1608794535850000000000) (9467818899256335799421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37871275597025343197684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (1 : Int) * 9467818899256335799421) * (37871275597025343197684 : Int) = (-3032640755856335799421 : Int) * 9467818899256335799421 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P02AtanReduced - ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3032640755856335799421) (37871275597025343197684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (1 : Int) * (9467818899256335799421 : Int) = (402198633962500000000 : Int) * 9467818899256335799421 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P02AtanReduced * ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (402198633962500000000) (9467818899256335799421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9467818899256335799421 + (402198633962500000000 : Int) * 1) * (9467818899256335799421 : Int) = (9870017533218835799421 : Int) * 1 * 9467818899256335799421 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P02AtanReduced * ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9870017533218835799421) (9467818899256335799421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37871275597025343197684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9467818899256335799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2322357066639726070452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9870017533218835799421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3032640755856335799421 : Int) * 9467818899256335799421 * (2322357066639726070452 : Int) = (-178390632697431517613 : Int) * 37871275597025343197684 * (9870017533218835799421 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P02AtanReduced - ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P02AtanReduced * ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-178390632697431517613) (2322357066639726070452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P02AtanRatio = N3.frac (-178390632697431517613) (2322357066639726070452) := rfl
  have hInt35 : (2322357066639726070452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2322357066639726070452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-178390632697431517613 : Int) * 2322357066639726070452 = (-178390632697431517613 : Int) * 2322357066639726070452 := rfl
  have hBridge38 : ((q11EdgeS003G021082P02AtanReduced - ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P02AtanReduced * ((q11EdgeS003G021082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P02AtanDown_exact : rdn q11EdgeS003G021082P02AtanRatio = q11EdgeS003G021082P02AtanDown := by
  have hBridge1 : q11EdgeS003G021082P02AtanRatio = N3.frac (-178390632697431517613) (2322357066639726070452) := rfl
  have hInt2 : 0 < (2322357066639726070452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84458405538 : Int) * 2322357066639726070452 ≤ (-178390632697431517613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1154617774510530944488 rfl
  have hInt4 : (-178390632697431517613 : Int) * 1099511627776 < ((-84458405538 : Int)+1) * 2322357066639726070452 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167739292129195125963 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P02AtanRatio) = N3.frac (-84458405538) 1099511627776 := root129_rdn_cert (-84458405538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84458405538 : Int) * 549755813888 = (-42229202769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P02AtanRatio) = q11EdgeS003G021082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P02AtanUp_exact : rup q11EdgeS003G021082P02AtanRatio = q11EdgeS003G021082P02AtanUp := by
  have hBridge1 : q11EdgeS003G021082P02AtanRatio = N3.frac (-178390632697431517613) (2322357066639726070452) := rfl
  have hInt2 : 0 < (2322357066639726070452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84458405537 : Int)-1) * 2322357066639726070452 < (-178390632697431517613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154617774510530944487 rfl
  have hInt4 : (-178390632697431517613 : Int) * 1099511627776 ≤ (-84458405537 : Int) * 2322357066639726070452 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1167739292129195125964 rfl
  have hBridge5 : (rup q11EdgeS003G021082P02AtanRatio) = N3.frac (-84458405537) 1099511627776 := root129_rup_cert (-84458405537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P02AtanUp = N3.frac (-84458405537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84458405537 : Int) * 1099511627776 = (-84458405537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P02AtanRatio) = q11EdgeS003G021082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P02AtanH0 : Rat := ((968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G021082P02AtanH1 : Rat := ((3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G021082P02AtanH2 : Rat := ((2116819622163364852719971030793251714180777248633512814686533701608516413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G021082P02AtanH3 : Rat := ((1000193440275699641883044992484298921810734843591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G021082P02AtanH4 : Rat := ((3308496253841682375035735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G021082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P02AtanP1 : Rat := ((1783305566505317267361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G021082P02AtanP2 : Rat := ((3180178743528850547216908403345188355904321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G021082P02AtanP3 : Rat := ((5671230455816884894833595785582665072515592773964093797692166881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G021082P02AtanP4 : Rat := ((10113536840792738586245942730284499666119128611214826600173132778870654182581706471041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G021082P02AtanP5 : Rat := ((18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G021082P02AtanP6 : Rat := ((32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G021082P02AtanH6_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 6 0 = q11EdgeS003G021082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P02AtanH5_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 5 1 = q11EdgeS003G021082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1783305566505317267361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH6)) = q11EdgeS003G021082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P02AtanDown ^ 2) 5 0 q11EdgeS003G021082P02AtanH6 q11EdgeS003G021082P02AtanH5 q11EdgeS003G021082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3ef39e1898e528d : q11EdgeS003G021082P02AtanH4 = N3.frac (3308496253841682375035735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanH4_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 4 2 = q11EdgeS003G021082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH4 = N3.frac (3308496253841682375035735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3ef39e1898e528d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1783305566505317267361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1783305566505317267361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH5) = N3.frac (-1783305566505317267361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1783305566505317267361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308496253841682375035735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH5)) = N3.frac (3308496253841682375035735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308496253841682375035735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308496253841682375035735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH5)) = q11EdgeS003G021082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P02AtanDown ^ 2) 4 1 q11EdgeS003G021082P02AtanH5 q11EdgeS003G021082P02AtanH4 q11EdgeS003G021082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_86b0609cb450dfef : q11EdgeS003G021082P02AtanH3 = N3.frac (1000193440275699641883044992484298921810734843591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanH3_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 3 3 = q11EdgeS003G021082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH3 = N3.frac (1000193440275699641883044992484298921810734843591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_86b0609cb450dfef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P02AtanH4 = N3.frac (3308496253841682375035735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3ef39e1898e528d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1783305566505317267361 : Int) * (3308496253841682375035735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-655562198470873483141190001163664886102682815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH4) = N3.frac (-655562198470873483141190001163664886102682815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-655562198470873483141190001163664886102682815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000193440275699641883044992484298921810734843591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH4)) = N3.frac (1000193440275699641883044992484298921810734843591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000193440275699641883044992484298921810734843591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000193440275699641883044992484298921810734843591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH4)) = q11EdgeS003G021082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P02AtanDown ^ 2) 3 2 q11EdgeS003G021082P02AtanH4 q11EdgeS003G021082P02AtanH3 q11EdgeS003G021082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_32b356170e159e3f : q11EdgeS003G021082P02AtanH2 = N3.frac (2116819622163364852719971030793251714180777248633512814686533701608516413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanH2_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 2 4 = q11EdgeS003G021082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH2 = N3.frac (2116819622163364852719971030793251714180777248633512814686533701608516413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32b356170e159e3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P02AtanH3 = N3.frac (1000193440275699641883044992484298921810734843591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_86b0609cb450dfef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1783305566505317267361 : Int) * (1000193440275699641883044992484298921810734843591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1783650529625758761986754957614425034832862958993248860704751864333351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH3) = N3.frac (-1783650529625758761986754957614425034832862958993248860704751864333351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1783650529625758761986754957614425034832862958993248860704751864333351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2116819622163364852719971030793251714180777248633512814686533701608516413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH3)) = N3.frac (2116819622163364852719971030793251714180777248633512814686533701608516413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2116819622163364852719971030793251714180777248633512814686533701608516413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2116819622163364852719971030793251714180777248633512814686533701608516413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH3)) = q11EdgeS003G021082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P02AtanDown ^ 2) 2 3 q11EdgeS003G021082P02AtanH3 q11EdgeS003G021082P02AtanH2 q11EdgeS003G021082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11b50423baafdaeb : q11EdgeS003G021082P02AtanH1 = N3.frac (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanH1_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 1 5 = q11EdgeS003G021082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH1 = N3.frac (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_11b50423baafdaeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P02AtanH2 = N3.frac (2116819622163364852719971030793251714180777248633512814686533701608516413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32b356170e159e3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1783305566505317267361 : Int) * (2116819622163364852719971030793251714180777248633512814686533701608516413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3774936215491611010112030617073651166569149538063568668597348862208625270207302442022477696093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH2) = N3.frac (-3774936215491611010112030617073651166569149538063568668597348862208625270207302442022477696093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3774936215491611010112030617073651166569149538063568668597348862208625270207302442022477696093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH2)) = N3.frac (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH2)) = q11EdgeS003G021082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P02AtanDown ^ 2) 1 4 q11EdgeS003G021082P02AtanH2 q11EdgeS003G021082P02AtanH1 q11EdgeS003G021082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae5f8135fd2d4c85 : q11EdgeS003G021082P02AtanH0 = N3.frac (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanH0_exact : hsum (-q11EdgeS003G021082P02AtanDown ^ 2) 0 6 = q11EdgeS003G021082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge8 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (-1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P02AtanH0 = N3.frac (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae5f8135fd2d4c85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P02AtanH1 = N3.frac (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_11b50423baafdaeb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1783305566505317267361 : Int) * (3200999444593956345571552020942832031352016149461244123797375996427259258664169544856902892968681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1902786709308277084395021638321947796745208609846448675385450301212045459692574807236622140054013457543705114625506947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH1) = N3.frac (-1902786709308277084395021638321947796745208609846448675385450301212045459692574807236622140054013457543705114625506947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1902786709308277084395021638321947796745208609846448675385450301212045459692574807236622140054013457543705114625506947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH1)) = N3.frac (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P02AtanDown ^ 2)) * q11EdgeS003G021082P02AtanH1)) = q11EdgeS003G021082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P02AtanDown ^ 2) 0 5 q11EdgeS003G021082P02AtanH1 q11EdgeS003G021082P02AtanH0 q11EdgeS003G021082P02AtanH1_exact hBridge33
theorem q11EdgeS003G021082P02AtanP0_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1af8470c0da86eb : q11EdgeS003G021082P02AtanP1 = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanP1_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP1 = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b1af8470c0da86eb
  have hBridge2 : q11EdgeS003G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge10 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1783305566505317267361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02AtanP0 * (q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1783305566505317267361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1783305566505317267361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P02AtanP0 * (q11EdgeS003G021082P02AtanDown ^ 2)) = q11EdgeS003G021082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02AtanDown ^ 2) 0 q11EdgeS003G021082P02AtanP0 q11EdgeS003G021082P02AtanP1 q11EdgeS003G021082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4e1dfcb5cbe33e7 : q11EdgeS003G021082P02AtanP2 = N3.frac (3180178743528850547216908403345188355904321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanP2_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP2 = N3.frac (3180178743528850547216908403345188355904321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a4e1dfcb5cbe33e7
  have hBridge2 : q11EdgeS003G021082P02AtanP1 = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b1af8470c0da86eb
  have hBridge3 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge10 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1783305566505317267361 : Int) * (1783305566505317267361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3180178743528850547216908403345188355904321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02AtanP1 * (q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (3180178743528850547216908403345188355904321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3180178743528850547216908403345188355904321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3180178743528850547216908403345188355904321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P02AtanP1 * (q11EdgeS003G021082P02AtanDown ^ 2)) = q11EdgeS003G021082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02AtanDown ^ 2) 1 q11EdgeS003G021082P02AtanP1 q11EdgeS003G021082P02AtanP2 q11EdgeS003G021082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6b2b4792a3fc450 : q11EdgeS003G021082P02AtanP3 = N3.frac (5671230455816884894833595785582665072515592773964093797692166881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanP3_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP3 = N3.frac (5671230455816884894833595785582665072515592773964093797692166881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6b2b4792a3fc450
  have hBridge2 : q11EdgeS003G021082P02AtanP2 = N3.frac (3180178743528850547216908403345188355904321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a4e1dfcb5cbe33e7
  have hBridge3 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge10 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3180178743528850547216908403345188355904321 : Int) * (1783305566505317267361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5671230455816884894833595785582665072515592773964093797692166881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02AtanP2 * (q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (5671230455816884894833595785582665072515592773964093797692166881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5671230455816884894833595785582665072515592773964093797692166881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5671230455816884894833595785582665072515592773964093797692166881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P02AtanP2 * (q11EdgeS003G021082P02AtanDown ^ 2)) = q11EdgeS003G021082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02AtanDown ^ 2) 2 q11EdgeS003G021082P02AtanP2 q11EdgeS003G021082P02AtanP3 q11EdgeS003G021082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eaa6254c51051686 : q11EdgeS003G021082P02AtanP4 = N3.frac (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanP4_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP4 = N3.frac (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eaa6254c51051686
  have hBridge2 : q11EdgeS003G021082P02AtanP3 = N3.frac (5671230455816884894833595785582665072515592773964093797692166881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6b2b4792a3fc450
  have hBridge3 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge10 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5671230455816884894833595785582665072515592773964093797692166881 : Int) * (1783305566505317267361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02AtanP3 * (q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P02AtanP3 * (q11EdgeS003G021082P02AtanDown ^ 2)) = q11EdgeS003G021082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02AtanDown ^ 2) 3 q11EdgeS003G021082P02AtanP3 q11EdgeS003G021082P02AtanP4 q11EdgeS003G021082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3fa34cb31b173b3e : q11EdgeS003G021082P02AtanP5 = N3.frac (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanP5_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP5 = N3.frac (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3fa34cb31b173b3e
  have hBridge2 : q11EdgeS003G021082P02AtanP4 = N3.frac (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eaa6254c51051686
  have hBridge3 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge10 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10113536840792738586245942730284499666119128611214826600173132778870654182581706471041 : Int) * (1783305566505317267361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02AtanP4 * (q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P02AtanP4 * (q11EdgeS003G021082P02AtanDown ^ 2)) = q11EdgeS003G021082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02AtanDown ^ 2) 4 q11EdgeS003G021082P02AtanP4 q11EdgeS003G021082P02AtanP5 q11EdgeS003G021082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ebd0c2d753786bfe : q11EdgeS003G021082P02AtanP6 = N3.frac (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanP6_exact : (q11EdgeS003G021082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P02AtanP6 = N3.frac (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebd0c2d753786bfe
  have hBridge2 : q11EdgeS003G021082P02AtanP5 = N3.frac (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3fa34cb31b173b3e
  have hBridge3 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42229202769 : Int) * (-42229202769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1783305566505317267361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P02AtanDown ^ 2) = (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanDown) := pow_two q11EdgeS003G021082P02AtanDown
  have hBridge10 : (q11EdgeS003G021082P02AtanDown ^ 2) = N3.frac (1783305566505317267361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18035526545242291372979548291207007218056050500827685243523191404344026383168672650802246192260648800992801 : Int) * (1783305566505317267361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P02AtanP5 * (q11EdgeS003G021082P02AtanDown ^ 2)) = N3.frac (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P02AtanP5 * (q11EdgeS003G021082P02AtanDown ^ 2)) = q11EdgeS003G021082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P02AtanDown ^ 2) 5 q11EdgeS003G021082P02AtanP5 q11EdgeS003G021082P02AtanP6 q11EdgeS003G021082P02AtanP5_exact hBridge19
def q11EdgeS003G021082P02AtanSeries : QI := ⟨((-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253 : Rat) / (385 * 2 ^ 507)), ((-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS003G021082P02AtanShifted : QI := ⟨((2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291 : Rat) / (36716461181640625 * 2 ^ 507)), ((2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G021082P02AtanPositive : QI := ⟨((21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243 : Rat) / (36716461181640625 * 2 ^ 507)), ((21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS003G021082P02AtanValue : QI := ⟨((1542044814105 : Rat) / 1099511627776), ((1542044814107 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3b6cb8794700130 : q11EdgeS003G021082P02AtanSeries.lo = N3.frac (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6f8d18df5cd5b9f : q11EdgeS003G021082P02AtanSeries.hi = N3.frac (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanSeries_exact : atser q11EdgeS003G021082P02AtanRatio = q11EdgeS003G021082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P02AtanRatio q11EdgeS003G021082P02AtanDown q11EdgeS003G021082P02AtanUp q11EdgeS003G021082P02AtanH0 q11EdgeS003G021082P02AtanP6 q11EdgeS003G021082P02AtanSeries
    q11EdgeS003G021082P02AtanDown_exact q11EdgeS003G021082P02AtanUp_exact q11EdgeS003G021082P02AtanH0_exact q11EdgeS003G021082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P02AtanDown = N3.frac (-42229202769) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G021082P02AtanUp = N3.frac (-84458405537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082P02AtanH0 = N3.frac (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae5f8135fd2d4c85
  have hBridge7 : q11EdgeS003G021082P02AtanP6 = N3.frac (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebd0c2d753786bfe
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42229202769 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42229202768 rfl
  have hBridge11 : q11EdgeS003G021082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-42229202769 : Int) * (968962645969851690706160526429216696360419567014422157222860499179402538989998694658010898380310307931931608566534439293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-40918520052247627707687925668043175396444462201367217224730573942047547927282083339758459337913977670798368947996520264525818002317 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanH0) = N3.frac (-40918520052247627707687925668043175396444462201367217224730573942047547927282083339758459337913977670798368947996520264525818002317) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P02AtanDown) = N3.frac (42229202769) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42229202769) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42229202769 : Int) * (32162854882984992013286822084119415005214392509906184799281434057442221732428430091694501988205648359855606828400969305153268161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1358211720483494995712934751945905951064859773617983119056041244308829975040578637122508387262409971059454700318085520823462397793900737809 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) = N3.frac (1358211720483494995712934751945905951064859773617983119056041244308829975040578637122508387262409971059454700318085520823462397793900737809) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1358211720483494995712934751945905951064859773617983119056041244308829975040578637122508387262409971059454700318085520823462397793900737809 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (104477824652576538131764211688146611620373828739844855312003172639140767310813741317116029789416151619958053870621963140266338291838518293 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) / (13 : Rat)) = N3.frac (104477824652576538131764211688146611620373828739844855312003172639140767310813741317116029789416151619958053870621963140266338291838518293) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-40918520052247627707687925668043175396444462201367217224730573942047547927282083339758459337913977670798368947996520264525818002317 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (104477824652576538131764211688146611620373828739844855312003172639140767310813741317116029789416151619958053870621963140266338291838518293 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanH0) - (((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) / (13 : Rat))) = N3.frac (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-40918520052247627707687925668043175396444462201367217224730573942047547927282083339758459337913977670798368947996520264525818002317 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (104477824652576538131764211688146611620373828739844855312003172639140767310813741317116029789416151619958053870621963140266338291838518293 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-12366863847895235357846206561158314743462068773957587598980543932295032738870831701033065054328870138860919905928838364311767403138235706805560604611009643 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanH0) + (((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) / (13 : Rat))) = N3.frac (-12366863847895235357846206561158314743462068773957587598980543932295032738870831701033065054328870138860919905928838364311767403138235706805560604611009643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-84458405537 : Int) * 549755813888 - (-42229202769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G021082P02AtanUp - q11EdgeS003G021082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-12366863847895235357846206561158314743462068773957587598980543932295032738870831701033065054328870138860919905928838364311767403138235706805560604611009643 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanH0) + (((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P02AtanUp - q11EdgeS003G021082P02AtanDown)) = N3.frac (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P02AtanSeries.lo = N3.frac (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3b6cb8794700130
  have hBridge53 : q11EdgeS003G021082P02AtanSeries.hi = N3.frac (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6f8d18df5cd5b9f
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanH0) - (((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) / (13 : Rat))) = q11EdgeS003G021082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P02AtanDown * q11EdgeS003G021082P02AtanH0) + (((-q11EdgeS003G021082P02AtanDown) * q11EdgeS003G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P02AtanUp - q11EdgeS003G021082P02AtanDown)) = q11EdgeS003G021082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9d6adf0ea72a0082 : q11EdgeS003G021082P02AtanShifted.lo = N3.frac (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c318b90415cf0696 : q11EdgeS003G021082P02AtanShifted.hi = N3.frac (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanShifted_exact : atanS q11EdgeS003G021082P02AtanReduced = q11EdgeS003G021082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P02AtanReduced q11EdgeS003G021082P02AtanRatio q11EdgeS003G021082P02AtanIndex q11EdgeS003G021082P02AtanSeries q11EdgeS003G021082P02AtanShifted
    q11EdgeS003G021082P02AtanIndex_exact q11EdgeS003G021082P02AtanRatio_exact q11EdgeS003G021082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P02AtanSeries.lo = N3.frac (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3b6cb8794700130
  have hBridge9 : q11EdgeS003G021082P02AtanSeries.hi = N3.frac (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6f8d18df5cd5b9f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-12366863847895315805771189045092676201905068646848535286828673612833622981313763839423894380909684318203857756365585732013247782049853711886045320270095253 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P02AtanSeries.lo) = N3.frac (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-12366863847748522321729060930166870049434924117254314859121411376987320894454844381764802143715305948226222102108460755854523561608115165956375303116512363 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P02AtanSeries.hi) = N3.frac (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P02AtanShifted.lo = N3.frac (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d6adf0ea72a0082
  have hBridge21 : q11EdgeS003G021082P02AtanShifted.hi = N3.frac (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c318b90415cf0696
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P02AtanSeries.lo) = q11EdgeS003G021082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P02AtanSeries.hi) = q11EdgeS003G021082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b5f5f5ed157c29d4 : q11EdgeS003G021082P02AtanPositive.lo = N3.frac (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf946333c6f566a2 : q11EdgeS003G021082P02AtanPositive.hi = N3.frac (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P02AtanPositive_exact : atanP q11EdgeS003G021082P02AtanMagnitude = q11EdgeS003G021082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P02AtanMagnitude q11EdgeS003G021082P02AtanReduced q11EdgeS003G021082P02AtanShifted q11EdgeS003G021082P02AtanPositive
    q11EdgeS003G021082P02AtanReduced_exact q11EdgeS003G021082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P02AtanMagnitude = N3.frac (9467818899256335799421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (9467818899256335799421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7859024363406335799420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P02AtanShifted.lo = N3.frac (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d6adf0ea72a0082
  have hBridge24 : q11EdgeS003G021082P02AtanShifted.hi = N3.frac (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c318b90415cf0696
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2589350041137942172827219749359540872847741828401556164432445636715688842800011729940309882787082626295770614709103168293712906562922489905698264156870225375759504760197 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P02AtanShifted.hi) = N3.frac (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2589350041123942855241774965839791241425828251692424103413527172445640076424432596439386040913148539104481594689880327995297187337100912210963836708717172631911079879291 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P02AtanShifted.lo) = N3.frac (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P02AtanPositive.lo = N3.frac (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5f5f5ed157c29d4
  have hBridge46 : q11EdgeS003G021082P02AtanPositive.hi = N3.frac (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf946333c6f566a2
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P02AtanShifted.hi) = q11EdgeS003G021082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P02AtanShifted.lo) = q11EdgeS003G021082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P02AtanValue_exact : atanI q11EdgeS003G021082P02AtanArgument = q11EdgeS003G021082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P02AtanArgument q11EdgeS003G021082P02AtanMagnitude q11EdgeS003G021082P02AtanPositive q11EdgeS003G021082P02AtanValue
    q11EdgeS003G021082P02AtanMagnitude_exact q11EdgeS003G021082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P02AtanArgument = N3.frac (9467818899256335799421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (9467818899256335799421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9467818899256335799421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P02AtanPositive.lo = N3.frac (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5f5f5ed157c29d4
  have hBridge10 : q11EdgeS003G021082P02AtanPositive.hi = N3.frac (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf946333c6f566a2
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1542044814105 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 776936498037737902476384537139205582571617206844357237982237468567327439844721367647175091997070384567126000456942849336864603925628629254926107416428649248127417581568 rfl
  have hInt13 : (21575744295697345255780394754539821499582973163431132969314656316693742449543468726924638563581155879779237759103427186952002337264422194304771583410294471622234076357243 : Int) * 1099511627776 < ((1542044814105 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14607040357919471813772126611281517972157474440208620593451688028466504489059083608305693383899818049308501116109348988291903020221904040734471879911571350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P02AtanPositive.lo) = N3.frac (1542044814105) 1099511627776 := root129_rdn_cert (1542044814105 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1542044814107 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 785372192780411251804840965979734036777323691611620084897249375787034178407195389770327570877019012652174948200098607980002572877342798968174039031705489213279923339263 rfl
  have hInt17 : (21575744295711344573442759422339357179586129295882368648107220239199056105076217487910731565099608991850291121502134469419796192073075231187649848979185187716029491174789 : Int) * 1099511627776 ≤ (1542044814107 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14598604663176798464443670182440989517951767955441357746536676121246797750496609586182540905019869421223452168366193229648765051270189871021223948296294510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS003G021082P02AtanPositive.hi) = N3.frac (1542044814107) 1099511627776 := root129_rup_cert (1542044814107 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P02AtanValue.lo = N3.frac (1542044814105) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082P02AtanValue.hi = N3.frac (1542044814107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542044814105 : Int) * 1099511627776 = (1542044814105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P02AtanPositive.lo) = q11EdgeS003G021082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542044814107 : Int) * 1099511627776 = (1542044814107 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P02AtanPositive.hi) = q11EdgeS003G021082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P02 : EV := ⟨⟨((-131222994915 : Rat) / 549755813888), ((-262445989827 : Rat) / 1099511627776)⟩, ⟨((348074241427 : Rat) / 549755813888), ((696148482855 : Rat) / 1099511627776)⟩, ⟨((1542044814105 : Rat) / 1099511627776), ((1542044814107 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082P02AtU_exact : edge q11EdgeS003G021082P02U q11EdgeS003G021082Y = q11EdgeS003G021082P02 := by
  refine q11Edge082_exact q11EdgeS003G021082P02U q11EdgeS003G021082Y q11EdgeS003G021082P02LogArgument q11EdgeS003G021082P02AtanArgument q11EdgeS003G021082P02LogValue q11EdgeS003G021082P02AtanValue q11EdgeS003G021082P02
    q11EdgeS003G021082P02LogArgument_exact q11EdgeS003G021082P02AtanArgument_exact q11EdgeS003G021082P02LogValue_exact q11EdgeS003G021082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P02U = N3.frac (9467818899256335799421) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (9467818899256335799421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9467818899256335799421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P02LogValue.lo = N3.frac (348074241427) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G021082P02LogValue.hi = N3.frac (696148482855) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (348074241427 : Int) * (549755813888 : Int) = (348074241427 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) = N3.frac (348074241427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (696148482855 : Int) * (1099511627776 : Int) = (696148482855 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) = N3.frac (696148482855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P02AtanValue.lo = N3.frac (1542044814105) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082P02AtanValue.hi = N3.frac (1542044814107) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((348074241427 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-201681572461 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) - (1 : Rat)) = N3.frac (-201681572461) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9467818899256335799421 : Int) * (-201681572461 : Int) * (2803045346394107712471050485760000 : Int) = (-1909484603377991947544274773345081 : Int) * 5098709782749406645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1909484603377991947544274773345081) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1542044814105 : Int) * (8759516707481586601472032768 : Int) = (3876301985887426575256640625 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.lo) = N3.frac (3876301985887426575256640625) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1909484603377991947544274773345081 : Int) * 8759516707481586601472032768 + (3876301985887426575256640625 : Int) * 2803045346394107712471050485760000) * (2803045346394107712471050485760000 : Int) = (-669067967894015443462149773345081 : Int) * 2803045346394107712471050485760000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.lo)) = N3.frac (-669067967894015443462149773345081) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((696148482855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-403363144921 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) - (1 : Rat)) = N3.frac (-403363144921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9467818899256335799421 : Int) * (-403363144921 : Int) * (5606090692788215424942100971520000 : Int) = (-3818969206746516076189293210890741 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3818969206746516076189293210890741) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1542044814107 : Int) * (8759516707481586601472032768 : Int) = (3876301985892454058181171875 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.hi) = N3.frac (3876301985892454058181171875) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3818969206746516076189293210890741 : Int) * 8759516707481586601472032768 + (3876301985892454058181171875 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (-1338135935775345478953343210890741 : Int) * 5606090692788215424942100971520000 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.hi)) = N3.frac (-1338135935775345478953343210890741) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2803045346394107712471050485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-262445989830 : Int) * 2803045346394107712471050485760000 ≤ (-669067967894015443462149773345081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 847392989151085620226052948230144 rfl
  have hInt80 : (-669067967894015443462149773345081 : Int) * 1099511627776 < ((-262445989830 : Int)+1) * 2803045346394107712471050485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1955652357243022092244997537529855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.lo))) = N3.frac (-262445989830) 1099511627776 := root129_rdn_cert (-262445989830 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-262445989827 : Int)-1) * 5606090692788215424942100971520000 < (-1338135935775345478953343210890741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4430358159874586496809749901737983 rfl
  have hInt84 : (-1338135935775345478953343210890741 : Int) * 1099511627776 ≤ (-262445989827 : Int) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1175732532913628928132351069782016 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.hi))) = N3.frac (-262445989827) 1099511627776 := root129_rup_cert (-262445989827 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P02.g.lo = N3.frac (-131222994915) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-262445989830 : Int) * 549755813888 = (-131222994915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.lo))) = q11EdgeS003G021082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P02.g.hi = N3.frac (-262445989827) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-262445989827 : Int) * 1099511627776 = (-262445989827 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P02AtanValue.hi))) = q11EdgeS003G021082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P02.l.lo = N3.frac (348074241427) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (348074241427 : Int) * 549755813888 = (348074241427 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.lo) = q11EdgeS003G021082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P02.l.hi = N3.frac (696148482855) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (696148482855 : Int) * 1099511627776 = (696148482855 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P02LogValue.hi) = q11EdgeS003G021082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P02.a.lo = N3.frac (1542044814105) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1542044814105 : Int) * 1099511627776 = (1542044814105 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082P02AtanValue.lo = q11EdgeS003G021082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P02.a.hi = N3.frac (1542044814107) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1542044814107 : Int) * 1099511627776 = (1542044814107 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082P02AtanValue.hi = q11EdgeS003G021082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P02_exact : edge (q11EdgeS003G021082X - pinnedEdge 2) q11EdgeS003G021082Y = q11EdgeS003G021082P02 := by
  rw [q11EdgeS003G021082P02U_exact]
  exact q11EdgeS003G021082P02AtU_exact

end Li2Lean.P0.Q11Data
end
