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
def q11EdgeS003G021082P08U : Rat := ((5643786562194280815671 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082P08LogArgument : Rat := ((34440546618185555692737022661541789079180241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082P08AtanArgument : Rat := ((5643786562194280815671 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082P08U_exact : q11EdgeS003G021082X - pinnedEdge 8 = q11EdgeS003G021082P08U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (40 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (5643786562194280815671 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 8) = N3.frac (5643786562194280815671) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P08U = N3.frac (5643786562194280815671) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5643786562194280815671 : Int) * 5098709782749406645000 = (5643786562194280815671 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 8) = q11EdgeS003G021082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P08LogArgument_exact : q11EdgeS003G021082P08U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P08LogArgument := by
  have hBridge1 : q11EdgeS003G021082P08U = N3.frac (5643786562194280815671) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5643786562194280815671 : Int) * (5643786562194280815671 : Int) * (25996841448704501507676213099570156025000000 : Int) = (31852326759604738757514522661541789079180241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082P08U * q11EdgeS003G021082P08U) = N3.frac (31852326759604738757514522661541789079180241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08U ^ 2) = (q11EdgeS003G021082P08U * q11EdgeS003G021082P08U) := pow_two q11EdgeS003G021082P08U
  have hBridge8 : (q11EdgeS003G021082P08U ^ 2) = N3.frac (31852326759604738757514522661541789079180241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((31852326759604738757514522661541789079180241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (34440546618185555692737022661541789079180241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P08U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P08LogArgument = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34440546618185555692737022661541789079180241 : Int) * 25996841448704501507676213099570156025000000 = (34440546618185555692737022661541789079180241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P08U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P08AtanArgument_exact : q11EdgeS003G021082P08U / q11EdgeS003G021082Y = q11EdgeS003G021082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P08U = N3.frac (5643786562194280815671) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5643786562194280815671 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (5643786562194280815671 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P08U / q11EdgeS003G021082Y) = N3.frac (5643786562194280815671) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P08AtanArgument = N3.frac (5643786562194280815671) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643786562194280815671 : Int) * 1608794535850000000000 = (5643786562194280815671 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P08U / q11EdgeS003G021082Y) = q11EdgeS003G021082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P08LogK : Int := 0
def q11EdgeS003G021082P08LogDown : Rat := ((1456630089019 : Rat) / 1099511627776)
def q11EdgeS003G021082P08LogUp : Rat := ((364157522255 : Rat) / 274877906944)
def q11EdgeS003G021082P08LogY : Rat := ((357118461243 : Rat) / 2556141716795)
theorem q11EdgeS003G021082P08LogK_exact : logRed q11EdgeS003G021082P08LogArgument = q11EdgeS003G021082P08LogK := by
  have hBridge1 : q11EdgeS003G021082P08LogArgument = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10845169579009693835283783024238735805813361 : Int) * 34440546618185555692737022661541789079180241 + (-14367651901289894936003312813526565071859205 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P08LogArgument.num = (34440546618185555692737022661541789079180241 : Int) ∧ q11EdgeS003G021082P08LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (10845169579009693835283783024238735805813361) (-14367651901289894936003312813526565071859205) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34440546618185555692737022661541789079180241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34440546618185555692737022661541789079180241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34440546618185555692737022661541789079180241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34440546618185555692737022661541789079180241 : Int) * 1 * (25996841448704501507676213099570156025000000 : Int) = (34440546618185555692737022661541789079180241 : Int) * 25996841448704501507676213099570156025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P08LogArgument / pow2z (0 : Int)) = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34440546618185555692737022661541789079180241 : Int) * 3 ≤ (4 : Int) * 25996841448704501507676213099570156025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665725940261338952493784413655256862459277 rfl
  have hBridge42 : (q11EdgeS003G021082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt45 : (2 : Int) * 25996841448704501507676213099570156025000000 ≤ (34440546618185555692737022661541789079180241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51327956957147664062858641785485055187540723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34440546618185555692737022661541789079180241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G021082P08LogDown_exact : rdn (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK) = q11EdgeS003G021082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogArgument = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34440546618185555692737022661541789079180241 : Int) * 1 * (25996841448704501507676213099570156025000000 : Int) = (34440546618185555692737022661541789079180241 : Int) * 25996841448704501507676213099570156025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK) = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25996841448704501507676213099570156025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1456630089019 : Int) * 25996841448704501507676213099570156025000000 ≤ (34440546618185555692737022661541789079180241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17145349979965088235922142965257744130974016 rfl
  have hInt18 : (34440546618185555692737022661541789079180241 : Int) * 1099511627776 < ((1456630089019 : Int)+1) * 25996841448704501507676213099570156025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8851491468739413271754070134312411894025983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK)) = N3.frac (1456630089019) 1099511627776 := root129_rdn_cert (1456630089019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P08LogDown = N3.frac (1456630089019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456630089019 : Int) * 1099511627776 = (1456630089019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK)) = q11EdgeS003G021082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P08LogUp_exact : rup (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK) = q11EdgeS003G021082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogArgument = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34440546618185555692737022661541789079180241 : Int) * 1 * (25996841448704501507676213099570156025000000 : Int) = (34440546618185555692737022661541789079180241 : Int) * 25996841448704501507676213099570156025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK) = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25996841448704501507676213099570156025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1456630089020 : Int)-1) * 25996841448704501507676213099570156025000000 < (34440546618185555692737022661541789079180241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17145349979965088235922142965257744130974015 rfl
  have hInt18 : (34440546618185555692737022661541789079180241 : Int) * 1099511627776 ≤ (1456630089020 : Int) * 25996841448704501507676213099570156025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8851491468739413271754070134312411894025984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK)) = N3.frac (1456630089020) 1099511627776 := root129_rup_cert (1456630089020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P08LogUp = N3.frac (364157522255) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456630089020 : Int) * 274877906944 = (364157522255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P08LogArgument / pow2z q11EdgeS003G021082P08LogK)) = q11EdgeS003G021082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P08LogY_exact : logCoordinate q11EdgeS003G021082P08LogDown = q11EdgeS003G021082P08LogY := by
  have hBridge1 : q11EdgeS003G021082P08LogDown = N3.frac (1456630089019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1456630089019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (357118461243 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P08LogDown - (1 : Rat)) = N3.frac (357118461243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1456630089019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2556141716795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P08LogDown + (1 : Rat)) = N3.frac (2556141716795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (357118461243 : Int) * 1099511627776 * (2556141716795 : Int) = (357118461243 : Int) * 1099511627776 * (2556141716795 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P08LogDown - (1 : Rat)) / (q11EdgeS003G021082P08LogDown + (1 : Rat))) = N3.frac (357118461243) (2556141716795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P08LogDown = ((q11EdgeS003G021082P08LogDown - (1 : Rat)) / (q11EdgeS003G021082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P08LogDown = N3.frac (357118461243) (2556141716795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt23 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357118461243 : Int) * 2556141716795 = (357118461243 : Int) * 2556141716795 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P08LogDown = q11EdgeS003G021082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P08LogH0 : Rat := ((922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068 : Rat) / 916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125)
def q11EdgeS003G021082P08LogH1 : Rat := ((142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221 : Rat) / 421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375)
def q11EdgeS003G021082P08LogH2 : Rat := ((4356477965464854651835432874935375552033948982483758551677060756104622438368 : Rat) / 21478319290843845676529090422440851365493792946712387012149559852628371203125)
def q11EdgeS003G021082P08LogH3 : Rat := ((476847744503316436681725877679455698826486972417607 : Rat) / 3287232619769091879364375635779504507685521695248125)
def q11EdgeS003G021082P08LogH4 : Rat := ((73020267597981702673737716 : Rat) / 646852187157629308522130475)
def q11EdgeS003G021082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P08LogP1 : Rat := ((127533595360568093105049 : Rat) / 6533860476339689985072025)
def q11EdgeS003G021082P08LogP2 : Rat := ((16264817945593115441972573007721284214149292401 : Rat) / 42691332724273920511225657607526032567344437600625)
def q11EdgeS003G021082P08LogP3 : Rat := ((2074310710486578810908066376282172125608323673100638758740130310432649 : Rat) / 278939211569400593201676498992738329421997310996264766391552725358810015625)
def q11EdgeS003G021082P08LogP4 : Rat := ((264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801 : Rat) / 1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625)
def q11EdgeS003G021082P08LogP5 : Rat := ((33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249 : Rat) / 11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625)
def q11EdgeS003G021082P08LogP6 : Rat := ((4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201 : Rat) / 77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625)
theorem q11EdgeS003G021082P08LogH6_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 6 0 = q11EdgeS003G021082P08LogH6 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P08LogH5_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 5 1 = q11EdgeS003G021082P08LogH5 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127533595360568093105049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6533860476339689985072025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH6)) = q11EdgeS003G021082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 5 0 q11EdgeS003G021082P08LogH6 q11EdgeS003G021082P08LogH5 q11EdgeS003G021082P08LogH6_exact hBridge32
theorem q11EdgeS003G021082P08LogH4_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 4 2 = q11EdgeS003G021082P08LogH4 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH4 = N3.frac (73020267597981702673737716) (646852187157629308522130475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71872465239736589835792275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127533595360568093105049 : Int) * (1 : Int) * (71872465239736589835792275 : Int) = (127533595360568093105049 : Int) * 6533860476339689985072025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH5) = N3.frac (127533595360568093105049) (71872465239736589835792275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71872465239736589835792275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646852187157629308522130475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71872465239736589835792275 + (127533595360568093105049 : Int) * 9) * (646852187157629308522130475 : Int) = (73020267597981702673737716 : Int) * 9 * 71872465239736589835792275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH5)) = N3.frac (73020267597981702673737716) (646852187157629308522130475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646852187157629308522130475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646852187157629308522130475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73020267597981702673737716 : Int) * 646852187157629308522130475 = (73020267597981702673737716 : Int) * 646852187157629308522130475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH5)) = q11EdgeS003G021082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 4 1 q11EdgeS003G021082P08LogH5 q11EdgeS003G021082P08LogH4 q11EdgeS003G021082P08LogH5_exact hBridge32
theorem q11EdgeS003G021082P08LogH3_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 3 3 = q11EdgeS003G021082P08LogH3 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH3 = N3.frac (476847744503316436681725877679455698826486972417607) (3287232619769091879364375635779504507685521695248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P08LogH4 = N3.frac (73020267597981702673737716) (646852187157629308522130475) := rfl
  have hInt19 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646852187157629308522130475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (469604659967013125623482233682786358240788813606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127533595360568093105049 : Int) * (73020267597981702673737716 : Int) * (469604659967013125623482233682786358240788813606875 : Int) = (1034726362329044436891949142381334369385451258676 : Int) * 6533860476339689985072025 * 646852187157629308522130475 := rfl
  have hBridge23 : ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH4) = N3.frac (1034726362329044436891949142381334369385451258676) (469604659967013125623482233682786358240788813606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469604659967013125623482233682786358240788813606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3287232619769091879364375635779504507685521695248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 469604659967013125623482233682786358240788813606875 + (1034726362329044436891949142381334369385451258676 : Int) * 7) * (3287232619769091879364375635779504507685521695248125 : Int) = (476847744503316436681725877679455698826486972417607 : Int) * 7 * 469604659967013125623482233682786358240788813606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH4)) = N3.frac (476847744503316436681725877679455698826486972417607) (3287232619769091879364375635779504507685521695248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3287232619769091879364375635779504507685521695248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3287232619769091879364375635779504507685521695248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476847744503316436681725877679455698826486972417607 : Int) * 3287232619769091879364375635779504507685521695248125 = (476847744503316436681725877679455698826486972417607 : Int) * 3287232619769091879364375635779504507685521695248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH4)) = q11EdgeS003G021082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 3 2 q11EdgeS003G021082P08LogH4 q11EdgeS003G021082P08LogH3 q11EdgeS003G021082P08LogH4_exact hBridge32
theorem q11EdgeS003G021082P08LogH2_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 2 4 = q11EdgeS003G021082P08LogH2 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH2 = N3.frac (4356477965464854651835432874935375552033948982483758551677060756104622438368) (21478319290843845676529090422440851365493792946712387012149559852628371203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P08LogH3 = N3.frac (476847744503316436681725877679455698826486972417607) (3287232619769091879364375635779504507685521695248125) := rfl
  have hInt19 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3287232619769091879364375635779504507685521695248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127533595360568093105049 : Int) * (476847744503316436681725877679455698826486972417607 : Int) * (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) = (60814107296085516529614790447205278935190393141281149247148785578948197743 : Int) * 6533860476339689985072025 * 3287232619769091879364375635779504507685521695248125 := rfl
  have hBridge23 : ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH3) = N3.frac (60814107296085516529614790447205278935190393141281149247148785578948197743) (21478319290843845676529090422440851365493792946712387012149559852628371203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21478319290843845676529090422440851365493792946712387012149559852628371203125 + (60814107296085516529614790447205278935190393141281149247148785578948197743 : Int) * 5) * (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) = (4356477965464854651835432874935375552033948982483758551677060756104622438368 : Int) * 5 * 21478319290843845676529090422440851365493792946712387012149559852628371203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH3)) = N3.frac (4356477965464854651835432874935375552033948982483758551677060756104622438368) (21478319290843845676529090422440851365493792946712387012149559852628371203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4356477965464854651835432874935375552033948982483758551677060756104622438368 : Int) * 21478319290843845676529090422440851365493792946712387012149559852628371203125 = (4356477965464854651835432874935375552033948982483758551677060756104622438368 : Int) * 21478319290843845676529090422440851365493792946712387012149559852628371203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH3)) = q11EdgeS003G021082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 2 3 q11EdgeS003G021082P08LogH3 q11EdgeS003G021082P08LogH2 q11EdgeS003G021082P08LogH3_exact hBridge32
theorem q11EdgeS003G021082P08LogH1_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 1 5 = q11EdgeS003G021082P08LogH1 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH1 = N3.frac (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221) (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P08LogH2 = N3.frac (4356477965464854651835432874935375552033948982483758551677060756104622438368) (21478319290843845676529090422440851365493792946712387012149559852628371203125) := rfl
  have hInt19 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21478319290843845676529090422440851365493792946712387012149559852628371203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140336341512648921912995837297541931747305108159259758001561267902343137799001010860449521639030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127533595360568093105049 : Int) * (4356477965464854651835432874935375552033948982483758551677060756104622438368 : Int) * (140336341512648921912995837297541931747305108159259758001561267902343137799001010860449521639030078125 : Int) = (555597298044825712562872257050292334691615324897535279446442368371016796451642349415394274752120032 : Int) * 6533860476339689985072025 * 21478319290843845676529090422440851365493792946712387012149559852628371203125 := rfl
  have hBridge23 : ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH2) = N3.frac (555597298044825712562872257050292334691615324897535279446442368371016796451642349415394274752120032) (140336341512648921912995837297541931747305108159259758001561267902343137799001010860449521639030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140336341512648921912995837297541931747305108159259758001561267902343137799001010860449521639030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140336341512648921912995837297541931747305108159259758001561267902343137799001010860449521639030078125 + (555597298044825712562872257050292334691615324897535279446442368371016796451642349415394274752120032 : Int) * 3) * (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 : Int) = (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221 : Int) * 3 * 140336341512648921912995837297541931747305108159259758001561267902343137799001010860449521639030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH2)) = N3.frac (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221) (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221 : Int) * 421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 = (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221 : Int) * 421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH2)) = q11EdgeS003G021082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 1 4 q11EdgeS003G021082P08LogH2 q11EdgeS003G021082P08LogH1 q11EdgeS003G021082P08LogH2_exact hBridge32
theorem q11EdgeS003G021082P08LogH0_exact : hsum (q11EdgeS003G021082P08LogY ^ 2) 0 6 = q11EdgeS003G021082P08LogH0 := by
  have hBridge1 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt2 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge6 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge8 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P08LogH0 = N3.frac (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068) (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P08LogH1 = N3.frac (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221) (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375) := rfl
  have hInt19 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127533595360568093105049 : Int) * (142003133406783399050684454068692808751379954133952363839900595007456188188355937908695704463286438221 : Int) * (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) = (6036723385277827764893048753001754695293651677132982855426970169450872068359695354051878467074628726019629698424019867225943 : Int) * 6533860476339689985072025 * 421009024537946765738987511892625795241915324477779274004683803707029413397003032581348564917090234375 := rfl
  have hBridge23 : ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH1) = N3.frac (6036723385277827764893048753001754695293651677132982855426970169450872068359695354051878467074628726019629698424019867225943) (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 + (6036723385277827764893048753001754695293651677132982855426970169450872068359695354051878467074628726019629698424019867225943 : Int) * 1) * (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) = (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068 : Int) * 1 * 916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH1)) = N3.frac (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068) (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068 : Int) * 916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 = (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068 : Int) * 916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P08LogY ^ 2) * q11EdgeS003G021082P08LogH1)) = q11EdgeS003G021082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 0 5 q11EdgeS003G021082P08LogH1 q11EdgeS003G021082P08LogH0 q11EdgeS003G021082P08LogH1_exact hBridge32
theorem q11EdgeS003G021082P08LogP0_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P08LogP0 := by
  have hBridge1 : q11EdgeS003G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P08LogP1_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P08LogP1 := by
  have hBridge1 : q11EdgeS003G021082P08LogP1 = N3.frac (127533595360568093105049) (6533860476339689985072025) := rfl
  have hBridge2 : q11EdgeS003G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt4 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge8 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge10 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (127533595360568093105049 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 1 * 6533860476339689985072025 := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogP0 * (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127533595360568093105049 : Int) * 6533860476339689985072025 = (127533595360568093105049 : Int) * 6533860476339689985072025 := rfl
  have hBridge19 : (q11EdgeS003G021082P08LogP0 * (q11EdgeS003G021082P08LogY ^ 2)) = q11EdgeS003G021082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 0 q11EdgeS003G021082P08LogP0 q11EdgeS003G021082P08LogP1 q11EdgeS003G021082P08LogP0_exact hBridge19
theorem q11EdgeS003G021082P08LogP2_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P08LogP2 := by
  have hBridge1 : q11EdgeS003G021082P08LogP2 = N3.frac (16264817945593115441972573007721284214149292401) (42691332724273920511225657607526032567344437600625) := rfl
  have hBridge2 : q11EdgeS003G021082P08LogP1 = N3.frac (127533595360568093105049) (6533860476339689985072025) := rfl
  have hBridge3 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt4 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge8 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge10 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge9.trans hBridge8
  have hInt11 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42691332724273920511225657607526032567344437600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127533595360568093105049 : Int) * (127533595360568093105049 : Int) * (42691332724273920511225657607526032567344437600625 : Int) = (16264817945593115441972573007721284214149292401 : Int) * 6533860476339689985072025 * 6533860476339689985072025 := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogP1 * (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (16264817945593115441972573007721284214149292401) (42691332724273920511225657607526032567344437600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42691332724273920511225657607526032567344437600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42691332724273920511225657607526032567344437600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16264817945593115441972573007721284214149292401 : Int) * 42691332724273920511225657607526032567344437600625 = (16264817945593115441972573007721284214149292401 : Int) * 42691332724273920511225657607526032567344437600625 := rfl
  have hBridge19 : (q11EdgeS003G021082P08LogP1 * (q11EdgeS003G021082P08LogY ^ 2)) = q11EdgeS003G021082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 1 q11EdgeS003G021082P08LogP1 q11EdgeS003G021082P08LogP2 q11EdgeS003G021082P08LogP1_exact hBridge19
theorem q11EdgeS003G021082P08LogP3_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P08LogP3 := by
  have hBridge1 : q11EdgeS003G021082P08LogP3 = N3.frac (2074310710486578810908066376282172125608323673100638758740130310432649) (278939211569400593201676498992738329421997310996264766391552725358810015625) := rfl
  have hBridge2 : q11EdgeS003G021082P08LogP2 = N3.frac (16264817945593115441972573007721284214149292401) (42691332724273920511225657607526032567344437600625) := rfl
  have hBridge3 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt4 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge8 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge10 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge9.trans hBridge8
  have hInt11 : (42691332724273920511225657607526032567344437600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278939211569400593201676498992738329421997310996264766391552725358810015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16264817945593115441972573007721284214149292401 : Int) * (127533595360568093105049 : Int) * (278939211569400593201676498992738329421997310996264766391552725358810015625 : Int) = (2074310710486578810908066376282172125608323673100638758740130310432649 : Int) * 42691332724273920511225657607526032567344437600625 * 6533860476339689985072025 := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogP2 * (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (2074310710486578810908066376282172125608323673100638758740130310432649) (278939211569400593201676498992738329421997310996264766391552725358810015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (278939211569400593201676498992738329421997310996264766391552725358810015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278939211569400593201676498992738329421997310996264766391552725358810015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2074310710486578810908066376282172125608323673100638758740130310432649 : Int) * 278939211569400593201676498992738329421997310996264766391552725358810015625 = (2074310710486578810908066376282172125608323673100638758740130310432649 : Int) * 278939211569400593201676498992738329421997310996264766391552725358810015625 := rfl
  have hBridge19 : (q11EdgeS003G021082P08LogP2 * (q11EdgeS003G021082P08LogY ^ 2)) = q11EdgeS003G021082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 2 q11EdgeS003G021082P08LogP2 q11EdgeS003G021082P08LogP3 q11EdgeS003G021082P08LogP2_exact hBridge19
theorem q11EdgeS003G021082P08LogP4_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P08LogP4 := by
  have hBridge1 : q11EdgeS003G021082P08LogP4 = N3.frac (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801) (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625) := rfl
  have hBridge2 : q11EdgeS003G021082P08LogP3 = N3.frac (2074310710486578810908066376282172125608323673100638758740130310432649) (278939211569400593201676498992738329421997310996264766391552725358810015625) := rfl
  have hBridge3 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt4 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge8 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge10 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge9.trans hBridge8
  have hInt11 : (278939211569400593201676498992738329421997310996264766391552725358810015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2074310710486578810908066376282172125608323673100638758740130310432649 : Int) * (127533595360568093105049 : Int) * (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 : Int) = (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801 : Int) * 278939211569400593201676498992738329421997310996264766391552725358810015625 * 6533860476339689985072025 := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogP3 * (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801) (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801 : Int) * 1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 = (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801 : Int) * 1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 := rfl
  have hBridge19 : (q11EdgeS003G021082P08LogP3 * (q11EdgeS003G021082P08LogY ^ 2)) = q11EdgeS003G021082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 3 q11EdgeS003G021082P08LogP3 q11EdgeS003G021082P08LogP4 q11EdgeS003G021082P08LogP3_exact hBridge19
theorem q11EdgeS003G021082P08LogP5_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P08LogP5 := by
  have hBridge1 : q11EdgeS003G021082P08LogP5 = N3.frac (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249) (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625) := rfl
  have hBridge2 : q11EdgeS003G021082P08LogP4 = N3.frac (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801) (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625) := rfl
  have hBridge3 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt4 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge8 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge10 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge9.trans hBridge8
  have hInt11 : (1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (264544302803287852393456009235121854708185777944544889058147997114306601914245203848996344801 : Int) * (127533595360568093105049 : Int) * (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 : Int) = (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249 : Int) * 1822549889774661323545400484383661451263702703367009844176120362368092698688324816369474307000390625 * 6533860476339689985072025 := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogP4 * (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249) (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249 : Int) * 11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 = (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249 : Int) * 11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 := rfl
  have hBridge19 : (q11EdgeS003G021082P08LogP4 * (q11EdgeS003G021082P08LogY ^ 2)) = q11EdgeS003G021082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 4 q11EdgeS003G021082P08LogP4 q11EdgeS003G021082P08LogP5 q11EdgeS003G021082P08LogP4_exact hBridge19
theorem q11EdgeS003G021082P08LogP6_exact : (q11EdgeS003G021082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P08LogP6 := by
  have hBridge1 : q11EdgeS003G021082P08LogP6 = N3.frac (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201) (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625) := rfl
  have hBridge2 : q11EdgeS003G021082P08LogP5 = N3.frac (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249) (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625) := rfl
  have hBridge3 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hInt4 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge8 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge10 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge9.trans hBridge8
  have hInt11 : (11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33738286068658112439152968864864794929381044278033453498887996301926632356301995976760677905049506023000251518000249 : Int) * (127533595360568093105049 : Int) * (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 : Int) = (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201 : Int) * 11908286690955918113049715930691897995764343509456636361543738829368726194741619602722074440578043497950296973362093759765625 * 6533860476339689985072025 := rfl
  have hBridge15 : (q11EdgeS003G021082P08LogP5 * (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201) (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201 : Int) * 77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 = (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201 : Int) * 77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 := rfl
  have hBridge19 : (q11EdgeS003G021082P08LogP5 * (q11EdgeS003G021082P08LogY ^ 2)) = q11EdgeS003G021082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08LogY ^ 2) 5 q11EdgeS003G021082P08LogP5 q11EdgeS003G021082P08LogP6 q11EdgeS003G021082P08LogP5_exact hBridge19
def q11EdgeS003G021082P08LogPositive : QI := ⟨((77312023527 : Rat) / 274877906944), ((4832001471 : Rat) / 17179869184)⟩
theorem q11EdgeS003G021082P08LogPositive_exact : logPos q11EdgeS003G021082P08LogArgument q11EdgeS003G021082P08LogK = q11EdgeS003G021082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P08LogArgument q11EdgeS003G021082P08LogK q11EdgeS003G021082P08LogDown q11EdgeS003G021082P08LogUp q11EdgeS003G021082P08LogY q11EdgeS003G021082P08LogH0 q11EdgeS003G021082P08LogP6 q11EdgeS003G021082P08LogPositive
    q11EdgeS003G021082P08LogDown_exact q11EdgeS003G021082P08LogUp_exact q11EdgeS003G021082P08LogY_exact q11EdgeS003G021082P08LogH0_exact q11EdgeS003G021082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P08LogDown = N3.frac (1456630089019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P08LogUp = N3.frac (364157522255) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G021082P08LogY = N3.frac (357118461243) (2556141716795) := rfl
  have hBridge7 : q11EdgeS003G021082P08LogH0 = N3.frac (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068) (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125) := rfl
  have hBridge8 : q11EdgeS003G021082P08LogP6 = N3.frac (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201) (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1456630089019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1456630089018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2556141716795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2556141716794 rfl
  have hInt15 : (0 : Int) * 2556141716795 ≤ (357118461243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357118461243 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G021082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357118461243 : Int) * (922974798588883522469721175416277900369148101905293982694294860030842789063464404763651610391583978068192496647305239369179068 : Int) * (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) = (329611339838129931309744441223914443754297031823192743615333651689138640350786837299898182200781418925125564125004083566053012764284861524 : Int) * 2556141716795 * 916938075203605694704828126663276145673854450228160999838867889861391916995104709409599731924509349342172866948881219501953125 := rfl
  have hBridge21 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0) = N3.frac (329611339838129931309744441223914443754297031823192743615333651689138640350786837299898182200781418925125564125004083566053012764284861524) (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (329611339838129931309744441223914443754297031823192743615333651689138640350786837299898182200781418925125564125004083566053012764284861524 : Int) * (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) = (659222679676259862619488882447828887508594063646385487230667303378277280701573674599796364401562837850251128250008167132106025528569723048 : Int) * 1 * 2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) = N3.frac (659222679676259862619488882447828887508594063646385487230667303378277280701573674599796364401562837850251128250008167132106025528569723048) (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198885932637988241068286433440445196303750734230381552759430348462681269756986056919455176116917249898169943111764655226553333235634865925424252026722264404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357118461243 : Int) * (4302764923639335377688092758650707058794989738439960503194148109392767554423937630736823731699470481061042672547539352441013377169565157201 : Int) * (198885932637988241068286433440445196303750734230381552759430348462681269756986056919455176116917249898169943111764655226553333235634865925424252026722264404296875 : Int) = (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * 2556141716795 * 77807083750958825745432248550974533958791657126236652422002180487550689568020515304198754545923321582441128805443726746105641379267283562812744140625 := rfl
  have hBridge31 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) = N3.frac (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843) (198885932637988241068286433440445196303750734230381552759430348462681269756986056919455176116917249898169943111764655226553333235634865925424252026722264404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2556141716795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (357118461243 : Int) * (357118461243 : Int) * (6533860476339689985072025 : Int) = (127533595360568093105049 : Int) * 2556141716795 * 2556141716795 := rfl
  have hBridge36 : (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) = N3.frac (127533595360568093105049) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G021082P08LogY ^ 2) = (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogY) := pow_two q11EdgeS003G021082P08LogY
  have hBridge38 : (q11EdgeS003G021082P08LogY ^ 2) = N3.frac (127533595360568093105049) (6533860476339689985072025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6533860476339689985072025 - (127533595360568093105049 : Int) * 1) * (6533860476339689985072025 : Int) = (6406326880979121891966976 : Int) * 1 * 6533860476339689985072025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2)) = N3.frac (6406326880979121891966976) (6533860476339689985072025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (198885932637988241068286433440445196303750734230381552759430348462681269756986056919455176116917249898169943111764655226553333235634865925424252026722264404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6533860476339689985072025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195003903300537217582400789032432053588269678050308060444053933079047221856698804338119234516038745572378945752636351618569192015950320388037212425420800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6406326880979121891966976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * 6533860476339689985072025 * (195003903300537217582400789032432053588269678050308060444053933079047221856698804338119234516038745572378945752636351618569192015950320388037212425420800000000000 : Int) = (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * 198885932637988241068286433440445196303750734230381552759430348462681269756986056919455176116917249898169943111764655226553333235634865925424252026722264404296875 * (6406326880979121891966976 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))) = N3.frac (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843) (195003903300537217582400789032432053588269678050308060444053933079047221856698804338119234516038745572378945752636351618569192015950320388037212425420800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (195003903300537217582400789032432053588269678050308060444053933079047221856698804338119234516038745572378945752636351618569192015950320388037212425420800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * (97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 : Int) = (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * 1 * 195003903300537217582400789032432053588269678050308060444053933079047221856698804338119234516038745572378945752636351618569192015950320388037212425420800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2)))) = N3.frac (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843) (97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G021082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G021082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G021082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G021082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((364157522255 : Int) * 1099511627776 - (1456630089019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G021082P08LogUp - q11EdgeS003G021082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1456630089019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1456630089019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1456630089019 : Int) = (1 : Int) * 1099511627776 * (1456630089019 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G021082P08LogUp - q11EdgeS003G021082P08LogDown) / q11EdgeS003G021082P08LogDown) = N3.frac (1) (1456630089019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((659222679676259862619488882447828887508594063646385487230667303378277280701573674599796364401562837850251128250008167132106025528569723048 : Int) * 97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 - (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * 2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375) * (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 : Int) = (301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359 : Int) * 2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 * 97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) = N3.frac (301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359) (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G021082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359 : Int) * 1 + (0 : Int) * 1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000) * (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 : Int) = (301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359 : Int) * 1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogK : Rat) * L2.lo)) = N3.frac (301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359) (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((659222679676259862619488882447828887508594063646385487230667303378277280701573674599796364401562837850251128250008167132106025528569723048 : Int) * 97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 + (1536596788620433845587183920772791481750825065189653742242390159308582784149052863973737631361839979514420533173337572309723353178373895631048520860843 : Int) * 2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375) * (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) = (60331371051396407408057785515787684977685001141594427234332299273363931602304138920033978679680270106520922184548647566239332583540734529354147543782853607066181 : Int) * 2343823665745647479637038008464470401881936826551162337583787486359497309296203089521043849615287097565530156018380353922255695793115234375 * 97501951650268608791200394516216026794134839025154030222026966539523610928349402169059617258019372786189472876318175809284596007975160194018606212710400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) = N3.frac (60331371051396407408057785515787684977685001141594427234332299273363931602304138920033978679680270106520922184548647566239332583540734529354147543782853607066181) (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1456630089019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((60331371051396407408057785515787684977685001141594427234332299273363931602304138920033978679680270106520922184548647566239332583540734529354147543782853607066181 : Int) * 1456630089019 + (1 : Int) * 214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000) * (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) = (60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181 : Int) * 214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 * 1456630089019 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogUp - q11EdgeS003G021082P08LogDown) / q11EdgeS003G021082P08LogDown)) = N3.frac (60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181) (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G021082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181 : Int) * 1 + (0 : Int) * 214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000) * (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Int) = (60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181 : Int) * 214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogUp - q11EdgeS003G021082P08LogDown) / q11EdgeS003G021082P08LogDown)) + ((q11EdgeS003G021082P08LogK : Rat) * L2.hi)) = N3.frac (60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181) (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (309248094108 : Int) * 1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 ≤ (301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9150552615868032163918836589339349731538403020529514225492703017049497908953055768212999468768660569073038763984468257755981716997742871045430723156881738563584 rfl
  have hInt114 : (301656855223176907690639382976020378631423593109453984737489114037487074506731873348890730390979122642644131373425986101383236326889758876846512015031200576392359 : Int) * 1099511627776 < ((309248094108 : Int)+1) * 1072521468152954696703204339678376294735483229276694332442296631934759720211843423859655789838213100648084201639499933902130556087726762134204668339814400000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063370915537086664539285503089036945003944826256164818216803928917710222302890368091442790369444440079011162875515465644374574370729019263159237616657518261436415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogK : Rat) * L2.lo))) = N3.frac (309248094108) 1099511627776 := root129_rdn_cert (309248094108 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((309248094144 : Int)-1) * 214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 < (60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89921190057269710970920333630241627870723378210610211416858772395808800638048883308092711101762079618640873660862836865573707223312652383165687071273447069843455 rfl
  have hInt118 : (60331371051543668057997437412537558776219055491184997591699891746389164482413532650483199273731445144880760908435381657020600276450229291996157578450373607066181 : Int) * 1099511627776 ≤ (309248094144 : Int) * 214504293630590939340640867935675258947096645855338866488459326386951944042368684771931157967642620129616840327899986780426111217545352426840933667962880000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124583103573321228369720534305433631076373267644728655071600553991143143404319801463838446865880540510975966667037149914852403994232700043675246596689432930156544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogUp - q11EdgeS003G021082P08LogDown) / q11EdgeS003G021082P08LogDown)) + ((q11EdgeS003G021082P08LogK : Rat) * L2.hi))) = N3.frac (309248094144) 1099511627776 := root129_rup_cert (309248094144 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G021082P08LogPositive.lo = N3.frac (77312023527) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G021082P08LogPositive.hi = N3.frac (4832001471) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (309248094108 : Int) * 274877906944 = (77312023527 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogK : Rat) * L2.lo))) = q11EdgeS003G021082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (309248094144 : Int) * 17179869184 = (4832001471 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P08LogY * q11EdgeS003G021082P08LogP6) / ((1 : Rat) - (q11EdgeS003G021082P08LogY ^ 2))))) + ((q11EdgeS003G021082P08LogUp - q11EdgeS003G021082P08LogDown) / q11EdgeS003G021082P08LogDown)) + ((q11EdgeS003G021082P08LogK : Rat) * L2.hi))) = q11EdgeS003G021082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G021082P08LogValue : QI := ⟨((77312023527 : Rat) / 274877906944), ((4832001471 : Rat) / 17179869184)⟩
theorem q11EdgeS003G021082P08LogValue_exact : logI q11EdgeS003G021082P08LogArgument = q11EdgeS003G021082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P08LogArgument q11EdgeS003G021082P08LogK q11EdgeS003G021082P08LogPositive q11EdgeS003G021082P08LogValue q11EdgeS003G021082P08LogK_exact q11EdgeS003G021082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P08LogArgument = N3.frac (34440546618185555692737022661541789079180241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (34440546618185555692737022661541789079180241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34440546618185555692737022661541789079180240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P08LogPositive.lo = N3.frac (77312023527) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G021082P08LogPositive.hi = N3.frac (4832001471) (17179869184) := rfl
  have hBridge11 : q11EdgeS003G021082P08LogValue.lo = N3.frac (77312023527) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G021082P08LogValue.hi = N3.frac (4832001471) (17179869184) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (77312023527 : Int) * 274877906944 = (77312023527 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G021082P08LogPositive.lo = q11EdgeS003G021082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4832001471 : Int) * 17179869184 = (4832001471 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS003G021082P08LogPositive.hi = q11EdgeS003G021082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P08AtanMagnitude : Rat := ((5643786562194280815671 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082P08AtanReduced : Rat := ((1608794535850000000000 : Rat) / 5643786562194280815671)
def q11EdgeS003G021082P08AtanRatio : Rat := ((791391581205719184329 : Rat) / 24183940784627123262684)
def q11EdgeS003G021082P08AtanDown : Rat := ((35980250423 : Rat) / 1099511627776)
def q11EdgeS003G021082P08AtanUp : Rat := ((4497531303 : Rat) / 137438953472)
def q11EdgeS003G021082P08AtanIndex : Nat := 1
theorem q11EdgeS003G021082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P08AtanArgument = q11EdgeS003G021082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P08AtanArgument = N3.frac (5643786562194280815671) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (5643786562194280815671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5643786562194280815671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P08AtanMagnitude = N3.frac (5643786562194280815671) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5643786562194280815671 : Int) * 1608794535850000000000 = (5643786562194280815671 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P08AtanArgument = q11EdgeS003G021082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P08AtanMagnitude = q11EdgeS003G021082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P08AtanMagnitude = N3.frac (5643786562194280815671) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (5643786562194280815671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4034992026344280815670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (5643786562194280815671 : Int) = (1608794535850000000000 : Int) * 1 * (5643786562194280815671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P08AtanMagnitude) = N3.frac (1608794535850000000000) (5643786562194280815671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P08AtanReduced = N3.frac (1608794535850000000000) (5643786562194280815671) := rfl
  have hInt14 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 5643786562194280815671 = (1608794535850000000000 : Int) * 5643786562194280815671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P08AtanMagnitude) = q11EdgeS003G021082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P08AtanIndex_exact : atIdx q11EdgeS003G021082P08AtanReduced = q11EdgeS003G021082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P08AtanReduced = N3.frac (1608794535850000000000) (5643786562194280815671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5643786562194280815671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5643786562194280815670 rfl
  have hInt12 : (1 : Int) * 5643786562194280815671 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7226569724605719184329 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5643786562194280815671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5643786562194280815670 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1608794535850000000000 : Int) * 8 < (3 : Int) * 5643786562194280815671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4061003399782842447012 rfl
  have hBridge25 : q11EdgeS003G021082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P08AtanIndex]
theorem q11EdgeS003G021082P08AtanRatio_exact : (q11EdgeS003G021082P08AtanReduced - (q11EdgeS003G021082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P08AtanReduced * ((q11EdgeS003G021082P08AtanIndex : Rat) / 4)) = q11EdgeS003G021082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P08AtanReduced = N3.frac (1608794535850000000000) (5643786562194280815671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22575146248777123262684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (1 : Int) * 5643786562194280815671) * (22575146248777123262684 : Int) = (791391581205719184329 : Int) * 5643786562194280815671 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P08AtanReduced - ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (791391581205719184329) (22575146248777123262684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (1 : Int) * (5643786562194280815671 : Int) = (402198633962500000000 : Int) * 5643786562194280815671 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P08AtanReduced * ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (402198633962500000000) (5643786562194280815671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5643786562194280815671 + (402198633962500000000 : Int) * 1) * (5643786562194280815671 : Int) = (6045985196156780815671 : Int) * 1 * 5643786562194280815671 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P08AtanReduced * ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6045985196156780815671) (5643786562194280815671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22575146248777123262684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5643786562194280815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24183940784627123262684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6045985196156780815671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (791391581205719184329 : Int) * 5643786562194280815671 * (24183940784627123262684 : Int) = (791391581205719184329 : Int) * 22575146248777123262684 * (6045985196156780815671 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P08AtanReduced - ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P08AtanReduced * ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (791391581205719184329) (24183940784627123262684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P08AtanRatio = N3.frac (791391581205719184329) (24183940784627123262684) := rfl
  have hInt35 : (24183940784627123262684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24183940784627123262684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (791391581205719184329 : Int) * 24183940784627123262684 = (791391581205719184329 : Int) * 24183940784627123262684 := rfl
  have hBridge38 : ((q11EdgeS003G021082P08AtanReduced - ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P08AtanReduced * ((q11EdgeS003G021082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P08AtanDown_exact : rdn q11EdgeS003G021082P08AtanRatio = q11EdgeS003G021082P08AtanDown := by
  have hBridge1 : q11EdgeS003G021082P08AtanRatio = N3.frac (791391581205719184329) (24183940784627123262684) := rfl
  have hInt2 : 0 < (24183940784627123262684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35980250423 : Int) * 24183940784627123262684 ≤ (791391581205719184329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13835785412870649206972 rfl
  have hInt4 : (791391581205719184329 : Int) * 1099511627776 < ((35980250423 : Int)+1) * 24183940784627123262684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10348155371756474055711 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P08AtanRatio) = N3.frac (35980250423) 1099511627776 := root129_rdn_cert (35980250423 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35980250423 : Int) * 1099511627776 = (35980250423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P08AtanRatio) = q11EdgeS003G021082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P08AtanUp_exact : rup q11EdgeS003G021082P08AtanRatio = q11EdgeS003G021082P08AtanUp := by
  have hBridge1 : q11EdgeS003G021082P08AtanRatio = N3.frac (791391581205719184329) (24183940784627123262684) := rfl
  have hInt2 : 0 < (24183940784627123262684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35980250424 : Int)-1) * 24183940784627123262684 < (791391581205719184329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13835785412870649206971 rfl
  have hInt4 : (791391581205719184329 : Int) * 1099511627776 ≤ (35980250424 : Int) * 24183940784627123262684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10348155371756474055712 rfl
  have hBridge5 : (rup q11EdgeS003G021082P08AtanRatio) = N3.frac (35980250424) 1099511627776 := root129_rup_cert (35980250424 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P08AtanUp = N3.frac (4497531303) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35980250424 : Int) * 137438953472 = (4497531303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P08AtanRatio) = q11EdgeS003G021082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P08AtanH0 : Rat := ((8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G021082P08AtanH1 : Rat := ((2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G021082P08AtanH2 : Rat := ((1223489241150209209614507458495401501259900275573449593825627406850971911413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G021082P08AtanH3 : Rat := ((144568258885145797500411193615853767512090031594399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G021082P08AtanH4 : Rat := ((13286532809976404796657575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P08AtanP1 : Rat := ((1294578420501791678929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082P08AtanP2 : Rat := ((1675933286828913758005899113402384622587041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082P08AtanP3 : Rat := ((2169627067329351360926417181918986840141402995575383318828159089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082P08AtanP4 : Rat := ((2808752381901166113217968635229352478054851295172457868698275998883781426111621135681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082P08AtanP5 : Rat := ((3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082P08AtanP6 : Rat := ((4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082P08AtanH6_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 6 0 = q11EdgeS003G021082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P08AtanH5_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 5 1 = q11EdgeS003G021082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1294578420501791678929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH6)) = q11EdgeS003G021082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P08AtanDown ^ 2) 5 0 q11EdgeS003G021082P08AtanH6 q11EdgeS003G021082P08AtanH5 q11EdgeS003G021082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d31cd0f074e80dcb : q11EdgeS003G021082P08AtanH4 = N3.frac (13286532809976404796657575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanH4_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 4 2 = q11EdgeS003G021082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH4 = N3.frac (13286532809976404796657575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d31cd0f074e80dcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1294578420501791678929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1294578420501791678929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH5) = N3.frac (-1294578420501791678929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1294578420501791678929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286532809976404796657575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH5)) = N3.frac (13286532809976404796657575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286532809976404796657575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286532809976404796657575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH5)) = q11EdgeS003G021082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P08AtanDown ^ 2) 4 1 q11EdgeS003G021082P08AtanH5 q11EdgeS003G021082P08AtanH4 q11EdgeS003G021082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9dc11a69f793a73 : q11EdgeS003G021082P08AtanH3 = N3.frac (144568258885145797500411193615853767512090031594399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanH3_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 3 3 = q11EdgeS003G021082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH3 = N3.frac (144568258885145797500411193615853767512090031594399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9dc11a69f793a73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P08AtanH4 = N3.frac (13286532809976404796657575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d31cd0f074e80dcb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1294578420501791678929 : Int) * (13286532809976404796657575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17200458659084485964800689008321633406755737175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH4) = N3.frac (-17200458659084485964800689008321633406755737175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17200458659084485964800689008321633406755737175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144568258885145797500411193615853767512090031594399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH4)) = N3.frac (144568258885145797500411193615853767512090031594399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144568258885145797500411193615853767512090031594399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144568258885145797500411193615853767512090031594399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH4)) = q11EdgeS003G021082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P08AtanDown ^ 2) 3 2 q11EdgeS003G021082P08AtanH4 q11EdgeS003G021082P08AtanH3 q11EdgeS003G021082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eae1d7e71728d526 : q11EdgeS003G021082P08AtanH2 = N3.frac (1223489241150209209614507458495401501259900275573449593825627406850971911413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanH2_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 2 4 = q11EdgeS003G021082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH2 = N3.frac (1223489241150209209614507458495401501259900275573449593825627406850971911413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eae1d7e71728d526
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P08AtanH3 = N3.frac (144568258885145797500411193615853767512090031594399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9dc11a69f793a73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1294578420501791678929 : Int) * (144568258885145797500411193615853767512090031594399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-187154948242226157343541903888206041709212992270868830529138128962718671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH3) = N3.frac (-187154948242226157343541903888206041709212992270868830529138128962718671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-187154948242226157343541903888206041709212992270868830529138128962718671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223489241150209209614507458495401501259900275573449593825627406850971911413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH3)) = N3.frac (1223489241150209209614507458495401501259900275573449593825627406850971911413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223489241150209209614507458495401501259900275573449593825627406850971911413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223489241150209209614507458495401501259900275573449593825627406850971911413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH3)) = q11EdgeS003G021082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P08AtanDown ^ 2) 2 3 q11EdgeS003G021082P08AtanH3 q11EdgeS003G021082P08AtanH2 q11EdgeS003G021082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d691e478f246d9e : q11EdgeS003G021082P08AtanH1 = N3.frac (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanH1_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 1 5 = q11EdgeS003G021082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH1 = N3.frac (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d691e478f246d9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P08AtanH2 = N3.frac (1223489241150209209614507458495401501259900275573449593825627406850971911413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eae1d7e71728d526
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1294578420501791678929 : Int) * (1223489241150209209614507458495401501259900275573449593825627406850971911413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1583902769309173541720529509069254239240470011652593437187533523811743081091967259783349526716677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH2) = N3.frac (-1583902769309173541720529509069254239240470011652593437187533523811743081091967259783349526716677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1583902769309173541720529509069254239240470011652593437187533523811743081091967259783349526716677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH2)) = N3.frac (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH2)) = q11EdgeS003G021082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P08AtanDown ^ 2) 1 4 q11EdgeS003G021082P08AtanH2 q11EdgeS003G021082P08AtanH1 q11EdgeS003G021082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d888390da2e7adc : q11EdgeS003G021082P08AtanH0 = N3.frac (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanH0_exact : hsum (-q11EdgeS003G021082P08AtanDown ^ 2) 0 6 = q11EdgeS003G021082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge8 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (-1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P08AtanH0 = N3.frac (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d888390da2e7adc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P08AtanH1 = N3.frac (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d691e478f246d9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1294578420501791678929 : Int) * (2465481123719341971624529541116763438126883253310281355851645523510852040195547868016737860885028603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3191758658921568165504254459514834403280806944839094966022420694756915392940006437812505991661825523213725800539557406187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH1) = N3.frac (-3191758658921568165504254459514834403280806944839094966022420694756915392940006437812505991661825523213725800539557406187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3191758658921568165504254459514834403280806944839094966022420694756915392940006437812505991661825523213725800539557406187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH1)) = N3.frac (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P08AtanDown ^ 2)) * q11EdgeS003G021082P08AtanH1)) = q11EdgeS003G021082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P08AtanDown ^ 2) 0 5 q11EdgeS003G021082P08AtanH1 q11EdgeS003G021082P08AtanH0 q11EdgeS003G021082P08AtanH1_exact hBridge33
theorem q11EdgeS003G021082P08AtanP0_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e565876dfde5bf2c : q11EdgeS003G021082P08AtanP1 = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanP1_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP1 = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e565876dfde5bf2c
  have hBridge2 : q11EdgeS003G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge10 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1294578420501791678929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08AtanP0 * (q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1294578420501791678929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1294578420501791678929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P08AtanP0 * (q11EdgeS003G021082P08AtanDown ^ 2)) = q11EdgeS003G021082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08AtanDown ^ 2) 0 q11EdgeS003G021082P08AtanP0 q11EdgeS003G021082P08AtanP1 q11EdgeS003G021082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6300524fbcf66d9 : q11EdgeS003G021082P08AtanP2 = N3.frac (1675933286828913758005899113402384622587041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanP2_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP2 = N3.frac (1675933286828913758005899113402384622587041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6300524fbcf66d9
  have hBridge2 : q11EdgeS003G021082P08AtanP1 = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e565876dfde5bf2c
  have hBridge3 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge10 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1294578420501791678929 : Int) * (1294578420501791678929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1675933286828913758005899113402384622587041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08AtanP1 * (q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (1675933286828913758005899113402384622587041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1675933286828913758005899113402384622587041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1675933286828913758005899113402384622587041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P08AtanP1 * (q11EdgeS003G021082P08AtanDown ^ 2)) = q11EdgeS003G021082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08AtanDown ^ 2) 1 q11EdgeS003G021082P08AtanP1 q11EdgeS003G021082P08AtanP2 q11EdgeS003G021082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5357ebaffb0514ea : q11EdgeS003G021082P08AtanP3 = N3.frac (2169627067329351360926417181918986840141402995575383318828159089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanP3_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP3 = N3.frac (2169627067329351360926417181918986840141402995575383318828159089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5357ebaffb0514ea
  have hBridge2 : q11EdgeS003G021082P08AtanP2 = N3.frac (1675933286828913758005899113402384622587041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6300524fbcf66d9
  have hBridge3 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge10 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1675933286828913758005899113402384622587041 : Int) * (1294578420501791678929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2169627067329351360926417181918986840141402995575383318828159089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08AtanP2 * (q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (2169627067329351360926417181918986840141402995575383318828159089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2169627067329351360926417181918986840141402995575383318828159089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2169627067329351360926417181918986840141402995575383318828159089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P08AtanP2 * (q11EdgeS003G021082P08AtanDown ^ 2)) = q11EdgeS003G021082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08AtanDown ^ 2) 2 q11EdgeS003G021082P08AtanP2 q11EdgeS003G021082P08AtanP3 q11EdgeS003G021082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_995fa8a5db9f363a : q11EdgeS003G021082P08AtanP4 = N3.frac (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanP4_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP4 = N3.frac (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_995fa8a5db9f363a
  have hBridge2 : q11EdgeS003G021082P08AtanP3 = N3.frac (2169627067329351360926417181918986840141402995575383318828159089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5357ebaffb0514ea
  have hBridge3 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge10 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2169627067329351360926417181918986840141402995575383318828159089 : Int) * (1294578420501791678929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08AtanP3 * (q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P08AtanP3 * (q11EdgeS003G021082P08AtanDown ^ 2)) = q11EdgeS003G021082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08AtanDown ^ 2) 3 q11EdgeS003G021082P08AtanP3 q11EdgeS003G021082P08AtanP4 q11EdgeS003G021082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a073de91c828c34d : q11EdgeS003G021082P08AtanP5 = N3.frac (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanP5_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP5 = N3.frac (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a073de91c828c34d
  have hBridge2 : q11EdgeS003G021082P08AtanP4 = N3.frac (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_995fa8a5db9f363a
  have hBridge3 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge10 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2808752381901166113217968635229352478054851295172457868698275998883781426111621135681 : Int) * (1294578420501791678929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08AtanP4 * (q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P08AtanP4 * (q11EdgeS003G021082P08AtanDown ^ 2)) = q11EdgeS003G021082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08AtanDown ^ 2) 4 q11EdgeS003G021082P08AtanP4 q11EdgeS003G021082P08AtanP5 q11EdgeS003G021082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b1cdb401c6a8130 : q11EdgeS003G021082P08AtanP6 = N3.frac (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanP6_exact : (q11EdgeS003G021082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P08AtanP6 = N3.frac (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4b1cdb401c6a8130
  have hBridge2 : q11EdgeS003G021082P08AtanP5 = N3.frac (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a073de91c828c34d
  have hBridge3 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35980250423 : Int) * (35980250423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294578420501791678929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P08AtanDown ^ 2) = (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanDown) := pow_two q11EdgeS003G021082P08AtanDown
  have hBridge10 : (q11EdgeS003G021082P08AtanDown ^ 2) = N3.frac (1294578420501791678929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3636150222142256796417272888299337249065933619983984594733999385892512471448646445225330933851330697765649 : Int) * (1294578420501791678929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P08AtanP5 * (q11EdgeS003G021082P08AtanDown ^ 2)) = N3.frac (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P08AtanP5 * (q11EdgeS003G021082P08AtanDown ^ 2)) = q11EdgeS003G021082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P08AtanDown ^ 2) 5 q11EdgeS003G021082P08AtanP5 q11EdgeS003G021082P08AtanP6 q11EdgeS003G021082P08AtanP5_exact hBridge19
def q11EdgeS003G021082P08AtanSeries : QI := ⟨((389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229 : Rat) / (3465 * 2 ^ 520)), ((389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G021082P08AtanShifted : QI := ⟨((314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973 : Rat) / (330448150634765625 * 2 ^ 520)), ((314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G021082P08AtanPositive : QI := ⟨((1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G021082P08AtanValue : QI := ⟨((355446130499 : Rat) / 274877906944), ((710892260999 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9c2d7a2ee83a660d : q11EdgeS003G021082P08AtanSeries.lo = N3.frac (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_712e153d44a5b0a2 : q11EdgeS003G021082P08AtanSeries.hi = N3.frac (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanSeries_exact : atser q11EdgeS003G021082P08AtanRatio = q11EdgeS003G021082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P08AtanRatio q11EdgeS003G021082P08AtanDown q11EdgeS003G021082P08AtanUp q11EdgeS003G021082P08AtanH0 q11EdgeS003G021082P08AtanP6 q11EdgeS003G021082P08AtanSeries
    q11EdgeS003G021082P08AtanDown_exact q11EdgeS003G021082P08AtanUp_exact q11EdgeS003G021082P08AtanH0_exact q11EdgeS003G021082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P08AtanDown = N3.frac (35980250423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P08AtanUp = N3.frac (4497531303) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G021082P08AtanH0 = N3.frac (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d888390da2e7adc
  have hBridge7 : q11EdgeS003G021082P08AtanP6 = N3.frac (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4b1cdb401c6a8130
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35980250423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35980250423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35980250423 : Int) * (8944304068912216694992255676530921310149149765208420376992212249718587094895414732953908643124015760402190765085030507141653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (321818300258919405889862769287225832642073660032730617952435864265642974952073087086125303496266224104669590925577362535551364874169219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanH0) = N3.frac (321818300258919405889862769287225832642073660032730617952435864265642974952073087086125303496266224104669590925577362535551364874169219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35980250423 : Int) * (4707281611288161743546954145394676817618200339310530270145711541152544289124142616376712940876526654627850083607202080693309921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (169369171185731003148147714410198424069055546610976450280764541950189813566285166672400552518322222155944477878288618029711944418330346583 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) = N3.frac (169369171185731003148147714410198424069055546610976450280764541950189813566285166672400552518322222155944477878288618029711944418330346583) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (169369171185731003148147714410198424069055546610976450280764541950189813566285166672400552518322222155944477878288618029711944418330346583 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (13028397783517769472934439570015263389927349739305880790828041688476139505098858974800042501409401704303421375252970617670149570640795891 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) / (13 : Rat)) = N3.frac (13028397783517769472934439570015263389927349739305880790828041688476139505098858974800042501409401704303421375252970617670149570640795891) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((321818300258919405889862769287225832642073660032730617952435864265642974952073087086125303496266224104669590925577362535551364874169219 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (13028397783517769472934439570015263389927349739305880790828041688476139505098858974800042501409401704303421375252970617670149570640795891 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanH0) - ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) / (13 : Rat))) = N3.frac (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((321818300258919405889862769287225832642073660032730617952435864265642974952073087086125303496266224104669590925577362535551364874169219 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (13028397783517769472934439570015263389927349739305880790828041688476139505098858974800042501409401704303421375252970617670149570640795891 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (389054452407500971159023151056356366422533579655935277665545938722898947400498214161372244034145181259998417928813415243407368312109398807481190913846786158859 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanH0) + ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) / (13 : Rat))) = N3.frac (389054452407500971159023151056356366422533579655935277665545938722898947400498214161372244034145181259998417928813415243407368312109398807481190913846786158859) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4497531303 : Int) * 1099511627776 - (35980250423 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G021082P08AtanUp - q11EdgeS003G021082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((389054452407500971159023151056356366422533579655935277665545938722898947400498214161372244034145181259998417928813415243407368312109398807481190913846786158859 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanH0) + ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P08AtanUp - q11EdgeS003G021082P08AtanDown)) = N3.frac (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082P08AtanSeries.lo = N3.frac (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c2d7a2ee83a660d
  have hBridge52 : q11EdgeS003G021082P08AtanSeries.hi = N3.frac (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712e153d44a5b0a2
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanH0) - ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) / (13 : Rat))) = q11EdgeS003G021082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanH0) + ((q11EdgeS003G021082P08AtanDown * q11EdgeS003G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P08AtanUp - q11EdgeS003G021082P08AtanDown)) = q11EdgeS003G021082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b02cdde055d160a : q11EdgeS003G021082P08AtanShifted.lo = N3.frac (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ac36b566681e688 : q11EdgeS003G021082P08AtanShifted.hi = N3.frac (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanShifted_exact : atanS q11EdgeS003G021082P08AtanReduced = q11EdgeS003G021082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P08AtanReduced q11EdgeS003G021082P08AtanRatio q11EdgeS003G021082P08AtanIndex q11EdgeS003G021082P08AtanSeries q11EdgeS003G021082P08AtanShifted
    q11EdgeS003G021082P08AtanIndex_exact q11EdgeS003G021082P08AtanRatio_exact q11EdgeS003G021082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P08AtanSeries.lo = N3.frac (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c2d7a2ee83a660d
  have hBridge9 : q11EdgeS003G021082P08AtanSeries.hi = N3.frac (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712e153d44a5b0a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (389054452407500971068736354416578223975097913435729502373349405029509193520059885260232597263810088564634123394046261432584658181606312427027054389306070634229 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P08AtanSeries.lo) = N3.frac (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (389054452418317829885868064138093600823766900905354170229880063760625926265600127236382731907862041907113417608882215559743042260442126043209924822433081618699 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P08AtanSeries.hi) = N3.frac (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P08AtanShifted.lo = N3.frac (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b02cdde055d160a
  have hBridge21 : q11EdgeS003G021082P08AtanShifted.hi = N3.frac (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ac36b566681e688
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P08AtanSeries.lo) = q11EdgeS003G021082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P08AtanSeries.hi) = q11EdgeS003G021082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a7bf8330a63c2b61 : q11EdgeS003G021082P08AtanPositive.lo = N3.frac (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddb91dbda00752d9 : q11EdgeS003G021082P08AtanPositive.hi = N3.frac (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P08AtanPositive_exact : atanP q11EdgeS003G021082P08AtanMagnitude = q11EdgeS003G021082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P08AtanMagnitude q11EdgeS003G021082P08AtanReduced q11EdgeS003G021082P08AtanShifted q11EdgeS003G021082P08AtanPositive
    q11EdgeS003G021082P08AtanReduced_exact q11EdgeS003G021082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P08AtanMagnitude = N3.frac (5643786562194280815671) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (5643786562194280815671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4034992026344280815670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P08AtanShifted.lo = N3.frac (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b02cdde055d160a
  have hBridge24 : q11EdgeS003G021082P08AtanShifted.hi = N3.frac (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ac36b566681e688
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (314965235157984715451057837598443479044975965833735206496925632070700416427691581206029964496746492087570067896456665916772074271091394029412947990245637781607584871207851291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P08AtanShifted.hi) = N3.frac (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (314965235156953139404980277782667804271656599975805815079005590791278296715902253788443824648559538393886065652486949447946284266570282084329186954179007498701951993092319973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P08AtanShifted.lo) = N3.frac (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P08AtanPositive.lo = N3.frac (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7bf8330a63c2b61
  have hBridge46 : q11EdgeS003G021082P08AtanPositive.hi = N3.frac (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb91dbda00752d9
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P08AtanShifted.hi) = q11EdgeS003G021082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P08AtanShifted.lo) = q11EdgeS003G021082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P08AtanValue_exact : atanI q11EdgeS003G021082P08AtanArgument = q11EdgeS003G021082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P08AtanArgument q11EdgeS003G021082P08AtanMagnitude q11EdgeS003G021082P08AtanPositive q11EdgeS003G021082P08AtanValue
    q11EdgeS003G021082P08AtanMagnitude_exact q11EdgeS003G021082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P08AtanArgument = N3.frac (5643786562194280815671) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (5643786562194280815671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5643786562194280815671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P08AtanPositive.lo = N3.frac (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7bf8330a63c2b61
  have hBridge10 : q11EdgeS003G021082P08AtanPositive.hi = N3.frac (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb91dbda00752d9
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1421784521996 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 794871673998249121741803132658530018192295125252160159957334045869443196942519666728703703818131537472646422259153861199777838621245014684618530894556838651765938243453845504 rfl
  have hInt13 : (1466678840108207356085324364545048709949595789084105297955980700750270133894208545917708954557090996488328149487993572114784019225811074848056572931186280998660485877418765029 : Int) * 1099511627776 < ((1421784521996 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 339358171637764036217767097292233088050771343701761789598626413175867163511700066538349383172794252980135813791045703404915940771904274008359803915161945348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P08AtanPositive.lo) = N3.frac (1421784521996) 1099511627776 := root129_rdn_cert (1421784521996 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1421784521998 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 794871692195198256008621943360329052758023427481947699718358537231599426622669933448747783198629135397436548906583805973302213965426000174380202206551649508716702187957256191 rfl
  have hInt17 : (1466678840109238932137073073589004450512713006091788504905116074374461863353777675630521646207549048848347417166917917535873720410583184616163802864218657725031010429582890267 : Int) * 1099511627776 ≤ (1421784521998 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339358153440814901950948286590434053485043041471974249837601921813710933831549799818305303792296655055345687143615758631391565427723288518598132603167134491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G021082P08AtanPositive.hi) = N3.frac (1421784521998) 1099511627776 := root129_rup_cert (1421784521998 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P08AtanValue.lo = N3.frac (355446130499) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G021082P08AtanValue.hi = N3.frac (710892260999) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1421784521996 : Int) * 274877906944 = (355446130499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P08AtanPositive.lo) = q11EdgeS003G021082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1421784521998 : Int) * 549755813888 = (710892260999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P08AtanPositive.hi) = q11EdgeS003G021082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P08 : EV := ⟨⟨((-597285350703 : Rat) / 1099511627776), ((-597285350681 : Rat) / 1099511627776)⟩, ⟨((77312023527 : Rat) / 549755813888), ((4832001471 : Rat) / 34359738368)⟩, ⟨((355446130499 : Rat) / 274877906944), ((710892260999 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G021082P08AtU_exact : edge q11EdgeS003G021082P08U q11EdgeS003G021082Y = q11EdgeS003G021082P08 := by
  refine q11Edge082_exact q11EdgeS003G021082P08U q11EdgeS003G021082Y q11EdgeS003G021082P08LogArgument q11EdgeS003G021082P08AtanArgument q11EdgeS003G021082P08LogValue q11EdgeS003G021082P08AtanValue q11EdgeS003G021082P08
    q11EdgeS003G021082P08LogArgument_exact q11EdgeS003G021082P08AtanArgument_exact q11EdgeS003G021082P08LogValue_exact q11EdgeS003G021082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P08U = N3.frac (5643786562194280815671) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (5643786562194280815671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5643786562194280815671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P08LogValue.lo = N3.frac (77312023527) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G021082P08LogValue.hi = N3.frac (4832001471) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (77312023527 : Int) * (549755813888 : Int) = (77312023527 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) = N3.frac (77312023527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4832001471 : Int) * (34359738368 : Int) = (4832001471 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) = N3.frac (4832001471) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P08AtanValue.lo = N3.frac (355446130499) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G021082P08AtanValue.hi = N3.frac (710892260999) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((77312023527 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-472443790361 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) - (1 : Rat)) = N3.frac (-472443790361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5643786562194280815671 : Int) * (-472443790361 : Int) * (2803045346394107712471050485760000 : Int) = (-2666371915431543693832034007547231 : Int) * 5098709782749406645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2666371915431543693832034007547231) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (355446130499 : Int) * (2189879176870396650368008192 : Int) = (893499675837214427951796875 : Int) * 1019741956549881329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.lo) = N3.frac (893499675837214427951796875) (2189879176870396650368008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2666371915431543693832034007547231 : Int) * 2189879176870396650368008192 + (893499675837214427951796875 : Int) * 2803045346394107712471050485760000) * (2803045346394107712471050485760000 : Int) = (-1522692330359909226053734007547231 : Int) * 2803045346394107712471050485760000 * 2189879176870396650368008192 := rfl
  have hBridge57 : ((q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.lo)) = N3.frac (-1522692330359909226053734007547231) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4832001471 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-29527736897 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) - (1 : Rat)) = N3.frac (-29527736897) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (175190334149631732029440655360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5643786562194280815671 : Int) * (-29527736897 : Int) * (175190334149631732029440655360000 : Int) = (-166648244711296850923267842512887 : Int) * 5098709782749406645000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) - (1 : Rat))) = N3.frac (-166648244711296850923267842512887) (175190334149631732029440655360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (710892260999 : Int) * (4379758353740793300736016384 : Int) = (1786999351676942597365859375 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.hi) = N3.frac (1786999351676942597365859375) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (175190334149631732029440655360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (175190334149631732029440655360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-166648244711296850923267842512887 : Int) * 4379758353740793300736016384 + (1786999351676942597365859375 : Int) * 175190334149631732029440655360000) * (175190334149631732029440655360000 : Int) = (-95168270644219147028633467512887 : Int) * 175190334149631732029440655360000 * 4379758353740793300736016384 := rfl
  have hBridge77 : ((q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.hi)) = N3.frac (-95168270644219147028633467512887) (175190334149631732029440655360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2803045346394107712471050485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-597285350703 : Int) * 2803045346394107712471050485760000 ≤ (-1522692330359909226053734007547231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362204426087048640796281477791744 rfl
  have hInt80 : (-1522692330359909226053734007547231 : Int) * 1099511627776 < ((-597285350703 : Int)+1) * 2803045346394107712471050485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1440840920307059071674769007968255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.lo))) = N3.frac (-597285350703) 1099511627776 := root129_rdn_cert (-597285350703 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (175190334149631732029440655360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-597285350681 : Int)-1) * 175190334149631732029440655360000 < (-95168270644219147028633467512887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7238812440455839039903328370687 rfl
  have hInt84 : (-95168270644219147028633467512887 : Int) * 1099511627776 ≤ (-597285350681 : Int) * 175190334149631732029440655360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167951521709175892989537326989312 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.hi))) = N3.frac (-597285350681) 1099511627776 := root129_rup_cert (-597285350681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P08.g.lo = N3.frac (-597285350703) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-597285350703 : Int) * 1099511627776 = (-597285350703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.lo))) = q11EdgeS003G021082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P08.g.hi = N3.frac (-597285350681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-597285350681 : Int) * 1099511627776 = (-597285350681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P08AtanValue.hi))) = q11EdgeS003G021082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P08.l.lo = N3.frac (77312023527) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (77312023527 : Int) * 549755813888 = (77312023527 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.lo) = q11EdgeS003G021082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P08.l.hi = N3.frac (4832001471) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4832001471 : Int) * 34359738368 = (4832001471 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P08LogValue.hi) = q11EdgeS003G021082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P08.a.lo = N3.frac (355446130499) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (355446130499 : Int) * 274877906944 = (355446130499 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G021082P08AtanValue.lo = q11EdgeS003G021082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P08.a.hi = N3.frac (710892260999) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (710892260999 : Int) * 549755813888 = (710892260999 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G021082P08AtanValue.hi = q11EdgeS003G021082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P08_exact : edge (q11EdgeS003G021082X - pinnedEdge 8) q11EdgeS003G021082Y = q11EdgeS003G021082P08 := by
  rw [q11EdgeS003G021082P08U_exact]
  exact q11EdgeS003G021082P08AtU_exact

end Li2Lean.P0.Q11Data
end
