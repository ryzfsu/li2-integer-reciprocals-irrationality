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
def q11EdgeS003G021082P00U : Rat := ((10742496344943687460671 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082P00LogArgument : Rat := ((117989447579709301464386768597075680171770241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082P00AtanArgument : Rat := ((10742496344943687460671 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082P00U_exact : q11EdgeS003G021082X - pinnedEdge 0 = q11EdgeS003G021082P00U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (8 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (10742496344943687460671 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 0) = N3.frac (10742496344943687460671) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P00U = N3.frac (10742496344943687460671) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10742496344943687460671 : Int) * 5098709782749406645000 = (10742496344943687460671 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 0) = q11EdgeS003G021082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P00LogArgument_exact : q11EdgeS003G021082P00U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P00LogArgument := by
  have hBridge1 : q11EdgeS003G021082P00U = N3.frac (10742496344943687460671) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10742496344943687460671 : Int) * (10742496344943687460671 : Int) * (25996841448704501507676213099570156025000000 : Int) = (115401227721128484529164268597075680171770241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082P00U * q11EdgeS003G021082P00U) = N3.frac (115401227721128484529164268597075680171770241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00U ^ 2) = (q11EdgeS003G021082P00U * q11EdgeS003G021082P00U) := pow_two q11EdgeS003G021082P00U
  have hBridge8 : (q11EdgeS003G021082P00U ^ 2) = N3.frac (115401227721128484529164268597075680171770241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115401227721128484529164268597075680171770241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (117989447579709301464386768597075680171770241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P00U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (117989447579709301464386768597075680171770241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P00LogArgument = N3.frac (117989447579709301464386768597075680171770241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117989447579709301464386768597075680171770241 : Int) * 25996841448704501507676213099570156025000000 = (117989447579709301464386768597075680171770241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P00U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P00AtanArgument_exact : q11EdgeS003G021082P00U / q11EdgeS003G021082Y = q11EdgeS003G021082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P00U = N3.frac (10742496344943687460671) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10742496344943687460671 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (10742496344943687460671 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P00U / q11EdgeS003G021082Y) = N3.frac (10742496344943687460671) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P00AtanArgument = N3.frac (10742496344943687460671) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10742496344943687460671 : Int) * 1608794535850000000000 = (10742496344943687460671 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P00U / q11EdgeS003G021082Y) = q11EdgeS003G021082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P00LogK : Int := 2
def q11EdgeS003G021082P00LogDown : Rat := ((1247562803203 : Rat) / 1099511627776)
def q11EdgeS003G021082P00LogUp : Rat := ((311890700801 : Rat) / 274877906944)
def q11EdgeS003G021082P00LogY : Rat := ((148051175427 : Rat) / 2347074430979)
theorem q11EdgeS003G021082P00LogK_exact : logRed q11EdgeS003G021082P00LogArgument = q11EdgeS003G021082P00LogK := by
  have hBridge1 : q11EdgeS003G021082P00LogArgument = N3.frac (117989447579709301464386768597075680171770241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3983989595252882205580180003542621705576639 : Int) * 117989447579709301464386768597075680171770241 + (18081763218609086792974338235200838203205693 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P00LogArgument.num = (117989447579709301464386768597075680171770241 : Int) ∧ q11EdgeS003G021082P00LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (-3983989595252882205580180003542621705576639) (18081763218609086792974338235200838203205693) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117989447579709301464386768597075680171770241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117989447579709301464386768597075680171770241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117989447579709301464386768597075680171770241 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (117989447579709301464386768597075680171770241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (117989447579709301464386768597075680171770241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P00LogArgument / pow2z (2 : Int)) = N3.frac (117989447579709301464386768597075680171770241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (117989447579709301464386768597075680171770241 : Int) * 3 ≤ (4 : Int) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61981120440144119729659103801895455884689277 rfl
  have hBridge42 : (q11EdgeS003G021082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (103987365794818006030704852398280624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103987365794818006030704852398280624099999999 rfl
  have hInt45 : (2 : Int) * 103987365794818006030704852398280624100000000 ≤ (117989447579709301464386768597075680171770241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145993611149491892331750600994665792315310723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117989447579709301464386768597075680171770241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G021082P00LogDown_exact : rdn (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK) = q11EdgeS003G021082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogArgument = N3.frac (117989447579709301464386768597075680171770241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117989447579709301464386768597075680171770241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (117989447579709301464386768597075680171770241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK) = N3.frac (117989447579709301464386768597075680171770241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103987365794818006030704852398280624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1247562803203 : Int) * 103987365794818006030704852398280624100000000 ≤ (117989447579709301464386768597075680171770241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78287827110691485873988159489145973085814016 rfl
  have hInt18 : (117989447579709301464386768597075680171770241 : Int) * 1099511627776 < ((1247562803203 : Int)+1) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25699538684126520156716692909134651014185983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK)) = N3.frac (1247562803203) 1099511627776 := root129_rdn_cert (1247562803203 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P00LogDown = N3.frac (1247562803203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1247562803203 : Int) * 1099511627776 = (1247562803203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK)) = q11EdgeS003G021082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P00LogUp_exact : rup (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK) = q11EdgeS003G021082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogArgument = N3.frac (117989447579709301464386768597075680171770241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117989447579709301464386768597075680171770241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (117989447579709301464386768597075680171770241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK) = N3.frac (117989447579709301464386768597075680171770241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103987365794818006030704852398280624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1247562803204 : Int)-1) * 103987365794818006030704852398280624100000000 < (117989447579709301464386768597075680171770241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78287827110691485873988159489145973085814015 rfl
  have hInt18 : (117989447579709301464386768597075680171770241 : Int) * 1099511627776 ≤ (1247562803204 : Int) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25699538684126520156716692909134651014185984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK)) = N3.frac (1247562803204) 1099511627776 := root129_rup_cert (1247562803204 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P00LogUp = N3.frac (311890700801) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1247562803204 : Int) * 274877906944 = (311890700801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P00LogArgument / pow2z q11EdgeS003G021082P00LogK)) = q11EdgeS003G021082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P00LogY_exact : logCoordinate q11EdgeS003G021082P00LogDown = q11EdgeS003G021082P00LogY := by
  have hBridge1 : q11EdgeS003G021082P00LogDown = N3.frac (1247562803203) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1247562803203 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (148051175427 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P00LogDown - (1 : Rat)) = N3.frac (148051175427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1247562803203 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2347074430979 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P00LogDown + (1 : Rat)) = N3.frac (2347074430979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148051175427 : Int) * 1099511627776 * (2347074430979 : Int) = (148051175427 : Int) * 1099511627776 * (2347074430979 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P00LogDown - (1 : Rat)) / (q11EdgeS003G021082P00LogDown + (1 : Rat))) = N3.frac (148051175427) (2347074430979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P00LogDown = ((q11EdgeS003G021082P00LogDown - (1 : Rat)) / (q11EdgeS003G021082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P00LogDown = N3.frac (148051175427) (2347074430979) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt23 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148051175427 : Int) * 2347074430979 = (148051175427 : Int) * 2347074430979 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P00LogDown = q11EdgeS003G021082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P00LogH0 : Rat := ((1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412 : Rat) / 1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385)
def q11EdgeS003G021082P00LogH1 : Rat := ((355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289 : Rat) / 1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955)
def q11EdgeS003G021082P00LogH2 : Rat := ((12908871725067765773315426688536570421707303726803108744720931067327583114592 : Rat) / 64360869562875318756186189372628087676875767441815606076673271501678058346585)
def q11EdgeS003G021082P00LogH3 : Rat := ((334847031748167716781628576856390858697841153288295 : Rat) / 2336674258334522505952846609979370413190283585747037)
def q11EdgeS003G021082P00LogH4 : Rat := ((60793614585017209941573812 : Rat) / 545367080070984266854945659)
def q11EdgeS003G021082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P00LogP1 : Rat := ((21919150545316328632329 : Rat) / 5508758384555396634898441)
def q11EdgeS003G021082P00LogP2 : Rat := ((480449160628241106852526673742241135663964241 : Rat) / 30346418939409383194192813116615200171302384230481)
def q11EdgeS003G021082P00LogP3 : Rat := ((10531037481181283425543110819127798890913075464695566898685892547289 : Rat) / 167171089773702126639444647721111916043833162186534041757592912991371580121)
def q11EdgeS003G021082P00LogP4 : Rat := ((230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081 : Rat) / 920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361)
def q11EdgeS003G021082P00LogP5 : Rat := ((5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649 : Rat) / 5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201)
def q11EdgeS003G021082P00LogP6 : Rat := ((110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521 : Rat) / 27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641)
theorem q11EdgeS003G021082P00LogH6_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 6 0 = q11EdgeS003G021082P00LogH6 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P00LogH5_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 5 1 = q11EdgeS003G021082P00LogH5 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919150545316328632329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5508758384555396634898441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH6)) = q11EdgeS003G021082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 5 0 q11EdgeS003G021082P00LogH6 q11EdgeS003G021082P00LogH5 q11EdgeS003G021082P00LogH6_exact hBridge32
theorem q11EdgeS003G021082P00LogH4_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 4 2 = q11EdgeS003G021082P00LogH4 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH4 = N3.frac (60793614585017209941573812) (545367080070984266854945659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60596342230109362983882851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919150545316328632329 : Int) * (1 : Int) * (60596342230109362983882851 : Int) = (21919150545316328632329 : Int) * 5508758384555396634898441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH5) = N3.frac (21919150545316328632329) (60596342230109362983882851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60596342230109362983882851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545367080070984266854945659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60596342230109362983882851 + (21919150545316328632329 : Int) * 9) * (545367080070984266854945659 : Int) = (60793614585017209941573812 : Int) * 9 * 60596342230109362983882851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH5)) = N3.frac (60793614585017209941573812) (545367080070984266854945659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545367080070984266854945659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545367080070984266854945659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60793614585017209941573812 : Int) * 545367080070984266854945659 = (60793614585017209941573812 : Int) * 545367080070984266854945659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH5)) = q11EdgeS003G021082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 4 1 q11EdgeS003G021082P00LogH5 q11EdgeS003G021082P00LogH4 q11EdgeS003G021082P00LogH5_exact hBridge32
theorem q11EdgeS003G021082P00LogH3_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 3 3 = q11EdgeS003G021082P00LogH3 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH3 = N3.frac (334847031748167716781628576856390858697841153288295) (2336674258334522505952846609979370413190283585747037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P00LogH4 = N3.frac (60793614585017209941573812) (545367080070984266854945659) := rfl
  have hInt19 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545367080070984266854945659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333810608333503215136120944282767201884326226535291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919150545316328632329 : Int) * (60793614585017209941573812 : Int) * (333810608333503215136120944282767201884326226535291 : Int) = (148060487809214520786804653374808116216418107572 : Int) * 5508758384555396634898441 * 545367080070984266854945659 := rfl
  have hBridge23 : ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH4) = N3.frac (148060487809214520786804653374808116216418107572) (333810608333503215136120944282767201884326226535291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333810608333503215136120944282767201884326226535291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2336674258334522505952846609979370413190283585747037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 333810608333503215136120944282767201884326226535291 + (148060487809214520786804653374808116216418107572 : Int) * 7) * (2336674258334522505952846609979370413190283585747037 : Int) = (334847031748167716781628576856390858697841153288295 : Int) * 7 * 333810608333503215136120944282767201884326226535291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH4)) = N3.frac (334847031748167716781628576856390858697841153288295) (2336674258334522505952846609979370413190283585747037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2336674258334522505952846609979370413190283585747037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2336674258334522505952846609979370413190283585747037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334847031748167716781628576856390858697841153288295 : Int) * 2336674258334522505952846609979370413190283585747037 = (334847031748167716781628576856390858697841153288295 : Int) * 2336674258334522505952846609979370413190283585747037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH4)) = q11EdgeS003G021082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 3 2 q11EdgeS003G021082P00LogH4 q11EdgeS003G021082P00LogH3 q11EdgeS003G021082P00LogH4_exact hBridge32
theorem q11EdgeS003G021082P00LogH2_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 2 4 = q11EdgeS003G021082P00LogH2 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH2 = N3.frac (12908871725067765773315426688536570421707303726803108744720931067327583114592) (64360869562875318756186189372628087676875767441815606076673271501678058346585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P00LogH3 = N3.frac (334847031748167716781628576856390858697841153288295) (2336674258334522505952846609979370413190283585747037) := rfl
  have hInt19 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2336674258334522505952846609979370413190283585747037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12872173912575063751237237874525617535375153488363121215334654300335611669317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919150545316328632329 : Int) * (334847031748167716781628576856390858697841153288295 : Int) * (12872173912575063751237237874525617535375153488363121215334654300335611669317 : Int) = (7339562498540404415637762802190577266430047687997505877255353398394289055 : Int) * 5508758384555396634898441 * 2336674258334522505952846609979370413190283585747037 := rfl
  have hBridge23 : ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH3) = N3.frac (7339562498540404415637762802190577266430047687997505877255353398394289055) (12872173912575063751237237874525617535375153488363121215334654300335611669317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12872173912575063751237237874525617535375153488363121215334654300335611669317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64360869562875318756186189372628087676875767441815606076673271501678058346585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12872173912575063751237237874525617535375153488363121215334654300335611669317 + (7339562498540404415637762802190577266430047687997505877255353398394289055 : Int) * 5) * (64360869562875318756186189372628087676875767441815606076673271501678058346585 : Int) = (12908871725067765773315426688536570421707303726803108744720931067327583114592 : Int) * 5 * 12872173912575063751237237874525617535375153488363121215334654300335611669317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH3)) = N3.frac (12908871725067765773315426688536570421707303726803108744720931067327583114592) (64360869562875318756186189372628087676875767441815606076673271501678058346585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64360869562875318756186189372628087676875767441815606076673271501678058346585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64360869562875318756186189372628087676875767441815606076673271501678058346585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12908871725067765773315426688536570421707303726803108744720931067327583114592 : Int) * 64360869562875318756186189372628087676875767441815606076673271501678058346585 = (12908871725067765773315426688536570421707303726803108744720931067327583114592 : Int) * 64360869562875318756186189372628087676875767441815606076673271501678058346585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH3)) = q11EdgeS003G021082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 2 3 q11EdgeS003G021082P00LogH3 q11EdgeS003G021082P00LogH2 q11EdgeS003G021082P00LogH3_exact hBridge32
theorem q11EdgeS003G021082P00LogH1_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 1 5 = q11EdgeS003G021082P00LogH1 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH1 = N3.frac (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289) (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P00LogH2 = N3.frac (12908871725067765773315426688536570421707303726803108744720931067327583114592) (64360869562875318756186189372628087676875767441815606076673271501678058346585) := rfl
  have hInt19 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64360869562875318756186189372628087676875767441815606076673271501678058346585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354548479841765637719171569981278818617347354617262984750766351053423809834523826197228050813854173985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919150545316328632329 : Int) * (12908871725067765773315426688536570421707303726803108744720931067327583114592 : Int) * (354548479841765637719171569981278818617347354617262984750766351053423809834523826197228050813854173985 : Int) = (282951502711937654049800366608860498779698365097835758310593894126003857243049254836295961442844768 : Int) * 5508758384555396634898441 * 64360869562875318756186189372628087676875767441815606076673271501678058346585 := rfl
  have hBridge23 : ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH2) = N3.frac (282951502711937654049800366608860498779698365097835758310593894126003857243049254836295961442844768) (354548479841765637719171569981278818617347354617262984750766351053423809834523826197228050813854173985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354548479841765637719171569981278818617347354617262984750766351053423809834523826197228050813854173985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 354548479841765637719171569981278818617347354617262984750766351053423809834523826197228050813854173985 + (282951502711937654049800366608860498779698365097835758310593894126003857243049254836295961442844768 : Int) * 3) * (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 : Int) = (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289 : Int) * 3 * 354548479841765637719171569981278818617347354617262984750766351053423809834523826197228050813854173985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH2)) = N3.frac (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289) (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289 : Int) * 1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 = (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289 : Int) * 1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH2)) = q11EdgeS003G021082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 1 4 q11EdgeS003G021082P00LogH2 q11EdgeS003G021082P00LogH1 q11EdgeS003G021082P00LogH2_exact hBridge32
theorem q11EdgeS003G021082P00LogH0_exact : hsum (q11EdgeS003G021082P00LogY ^ 2) 0 6 = q11EdgeS003G021082P00LogH0 := by
  have hBridge1 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt2 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge6 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge8 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P00LogH0 = N3.frac (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412) (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P00LogH1 = N3.frac (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289) (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955) := rfl
  have hInt19 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21919150545316328632329 : Int) * (355397334349901450681320971081105400113686449712556492025698132735801821406252973961736938698182708289 : Int) * (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) = (2596669225006537318702014614274098659371168545975852160426760670154023973246195944626634715918269398499361939111938847225027 : Int) * 5508758384555396634898441 * 1063645439525296913157514709943836455852042063851788954252299053160271429503571478591684152441562521955 := rfl
  have hBridge23 : ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH1) = N3.frac (2596669225006537318702014614274098659371168545975852160426760670154023973246195944626634715918269398499361939111938847225027) (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 + (2596669225006537318702014614274098659371168545975852160426760670154023973246195944626634715918269398499361939111938847225027 : Int) * 1) * (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) = (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412 : Int) * 1 * 1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH1)) = N3.frac (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412) (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412 : Int) * 1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 = (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412 : Int) * 1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P00LogY ^ 2) * q11EdgeS003G021082P00LogH1)) = q11EdgeS003G021082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 0 5 q11EdgeS003G021082P00LogH1 q11EdgeS003G021082P00LogH0 q11EdgeS003G021082P00LogH1_exact hBridge32
theorem q11EdgeS003G021082P00LogP0_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P00LogP0 := by
  have hBridge1 : q11EdgeS003G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P00LogP1_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P00LogP1 := by
  have hBridge1 : q11EdgeS003G021082P00LogP1 = N3.frac (21919150545316328632329) (5508758384555396634898441) := rfl
  have hBridge2 : q11EdgeS003G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt4 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge8 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge10 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21919150545316328632329 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 1 * 5508758384555396634898441 := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogP0 * (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21919150545316328632329 : Int) * 5508758384555396634898441 = (21919150545316328632329 : Int) * 5508758384555396634898441 := rfl
  have hBridge19 : (q11EdgeS003G021082P00LogP0 * (q11EdgeS003G021082P00LogY ^ 2)) = q11EdgeS003G021082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 0 q11EdgeS003G021082P00LogP0 q11EdgeS003G021082P00LogP1 q11EdgeS003G021082P00LogP0_exact hBridge19
theorem q11EdgeS003G021082P00LogP2_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P00LogP2 := by
  have hBridge1 : q11EdgeS003G021082P00LogP2 = N3.frac (480449160628241106852526673742241135663964241) (30346418939409383194192813116615200171302384230481) := rfl
  have hBridge2 : q11EdgeS003G021082P00LogP1 = N3.frac (21919150545316328632329) (5508758384555396634898441) := rfl
  have hBridge3 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt4 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge8 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge10 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge9.trans hBridge8
  have hInt11 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30346418939409383194192813116615200171302384230481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21919150545316328632329 : Int) * (21919150545316328632329 : Int) * (30346418939409383194192813116615200171302384230481 : Int) = (480449160628241106852526673742241135663964241 : Int) * 5508758384555396634898441 * 5508758384555396634898441 := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogP1 * (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (480449160628241106852526673742241135663964241) (30346418939409383194192813116615200171302384230481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30346418939409383194192813116615200171302384230481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30346418939409383194192813116615200171302384230481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (480449160628241106852526673742241135663964241 : Int) * 30346418939409383194192813116615200171302384230481 = (480449160628241106852526673742241135663964241 : Int) * 30346418939409383194192813116615200171302384230481 := rfl
  have hBridge19 : (q11EdgeS003G021082P00LogP1 * (q11EdgeS003G021082P00LogY ^ 2)) = q11EdgeS003G021082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 1 q11EdgeS003G021082P00LogP1 q11EdgeS003G021082P00LogP2 q11EdgeS003G021082P00LogP1_exact hBridge19
theorem q11EdgeS003G021082P00LogP3_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P00LogP3 := by
  have hBridge1 : q11EdgeS003G021082P00LogP3 = N3.frac (10531037481181283425543110819127798890913075464695566898685892547289) (167171089773702126639444647721111916043833162186534041757592912991371580121) := rfl
  have hBridge2 : q11EdgeS003G021082P00LogP2 = N3.frac (480449160628241106852526673742241135663964241) (30346418939409383194192813116615200171302384230481) := rfl
  have hBridge3 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt4 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge8 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge10 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge9.trans hBridge8
  have hInt11 : (30346418939409383194192813116615200171302384230481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167171089773702126639444647721111916043833162186534041757592912991371580121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (480449160628241106852526673742241135663964241 : Int) * (21919150545316328632329 : Int) * (167171089773702126639444647721111916043833162186534041757592912991371580121 : Int) = (10531037481181283425543110819127798890913075464695566898685892547289 : Int) * 30346418939409383194192813116615200171302384230481 * 5508758384555396634898441 := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogP2 * (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (10531037481181283425543110819127798890913075464695566898685892547289) (167171089773702126639444647721111916043833162186534041757592912991371580121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167171089773702126639444647721111916043833162186534041757592912991371580121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167171089773702126639444647721111916043833162186534041757592912991371580121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10531037481181283425543110819127798890913075464695566898685892547289 : Int) * 167171089773702126639444647721111916043833162186534041757592912991371580121 = (10531037481181283425543110819127798890913075464695566898685892547289 : Int) * 167171089773702126639444647721111916043833162186534041757592912991371580121 := rfl
  have hBridge19 : (q11EdgeS003G021082P00LogP2 * (q11EdgeS003G021082P00LogY ^ 2)) = q11EdgeS003G021082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 2 q11EdgeS003G021082P00LogP2 q11EdgeS003G021082P00LogP3 q11EdgeS003G021082P00LogP2_exact hBridge19
theorem q11EdgeS003G021082P00LogP4_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P00LogP4 := by
  have hBridge1 : q11EdgeS003G021082P00LogP4 = N3.frac (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081) (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361) := rfl
  have hBridge2 : q11EdgeS003G021082P00LogP3 = N3.frac (10531037481181283425543110819127798890913075464695566898685892547289) (167171089773702126639444647721111916043833162186534041757592912991371580121) := rfl
  have hBridge3 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt4 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge8 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge10 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge9.trans hBridge8
  have hInt11 : (167171089773702126639444647721111916043833162186534041757592912991371580121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10531037481181283425543110819127798890913075464695566898685892547289 : Int) * (21919150545316328632329 : Int) * (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 : Int) = (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081 : Int) * 167171089773702126639444647721111916043833162186534041757592912991371580121 * 5508758384555396634898441 := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogP3 * (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081) (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081 : Int) * 920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 = (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081 : Int) * 920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 := rfl
  have hBridge19 : (q11EdgeS003G021082P00LogP3 * (q11EdgeS003G021082P00LogY ^ 2)) = q11EdgeS003G021082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 3 q11EdgeS003G021082P00LogP3 q11EdgeS003G021082P00LogP4 q11EdgeS003G021082P00LogP3_exact hBridge19
theorem q11EdgeS003G021082P00LogP5_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P00LogP5 := by
  have hBridge1 : q11EdgeS003G021082P00LogP5 = N3.frac (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649) (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201) := rfl
  have hBridge2 : q11EdgeS003G021082P00LogP4 = N3.frac (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081) (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361) := rfl
  have hBridge3 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt4 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge8 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge10 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge9.trans hBridge8
  have hInt11 : (920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230831395948381424524220256893395457833850513135434659674185156213131755119355583326706081 : Int) * (21919150545316328632329 : Int) * (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 : Int) = (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649 : Int) * 920905142446144513556289792159165762642460661343540220131860652086815090479282665447345586529491361 * 5508758384555396634898441 := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogP4 * (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649) (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649 : Int) * 5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 = (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649 : Int) * 5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 := rfl
  have hBridge19 : (q11EdgeS003G021082P00LogP4 * (q11EdgeS003G021082P00LogY ^ 2)) = q11EdgeS003G021082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 4 q11EdgeS003G021082P00LogP4 q11EdgeS003G021082P00LogP5 q11EdgeS003G021082P00LogP4_exact hBridge19
theorem q11EdgeS003G021082P00LogP6_exact : (q11EdgeS003G021082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P00LogP6 := by
  have hBridge1 : q11EdgeS003G021082P00LogP6 = N3.frac (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521) (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641) := rfl
  have hBridge2 : q11EdgeS003G021082P00LogP5 = N3.frac (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649) (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201) := rfl
  have hBridge3 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hInt4 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge8 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge10 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge9.trans hBridge8
  have hInt11 : (5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5059628118378094073006884177485884389877613813970615001149271984681655605593642659251147604235531075583297492649 : Int) * (21919150545316328632329 : Int) * (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 : Int) = (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521 : Int) * 5073043924830380474704071174681609100400195976543350535634464107645955786777018154743061386169034038384734483738621621868201 * 5508758384555396634898441 := rfl
  have hBridge15 : (q11EdgeS003G021082P00LogP5 * (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521) (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521 : Int) * 27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 = (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521 : Int) * 27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 := rfl
  have hBridge19 : (q11EdgeS003G021082P00LogP5 * (q11EdgeS003G021082P00LogY ^ 2)) = q11EdgeS003G021082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00LogY ^ 2) 5 q11EdgeS003G021082P00LogP5 q11EdgeS003G021082P00LogP6 q11EdgeS003G021082P00LogP5_exact hBridge19
def q11EdgeS003G021082P00LogPositive : QI := ⟨((1663143438139 : Rat) / 1099511627776), ((415785859535 : Rat) / 274877906944)⟩
theorem q11EdgeS003G021082P00LogPositive_exact : logPos q11EdgeS003G021082P00LogArgument q11EdgeS003G021082P00LogK = q11EdgeS003G021082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P00LogArgument q11EdgeS003G021082P00LogK q11EdgeS003G021082P00LogDown q11EdgeS003G021082P00LogUp q11EdgeS003G021082P00LogY q11EdgeS003G021082P00LogH0 q11EdgeS003G021082P00LogP6 q11EdgeS003G021082P00LogPositive
    q11EdgeS003G021082P00LogDown_exact q11EdgeS003G021082P00LogUp_exact q11EdgeS003G021082P00LogY_exact q11EdgeS003G021082P00LogH0_exact q11EdgeS003G021082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P00LogDown = N3.frac (1247562803203) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P00LogUp = N3.frac (311890700801) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G021082P00LogY = N3.frac (148051175427) (2347074430979) := rfl
  have hBridge7 : q11EdgeS003G021082P00LogH0 = N3.frac (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412) (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385) := rfl
  have hBridge8 : q11EdgeS003G021082P00LogP6 = N3.frac (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521) (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1247562803203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247562803202 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2347074430979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2347074430978 rfl
  have hInt15 : (0 : Int) * 2347074430979 ≤ (148051175427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148051175427 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G021082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148051175427 : Int) * (1955718580284703020079769416866693602313446619515165808379695442113847001882398185520705268390996374176622138178481263266482412 : Int) * (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) = (289546434615573950430426645470240347189566658506839934783414556525229486181528932987992427031318522220544016861754163744298558628222089924 : Int) * 2347074430979 * 1953121911059696482761067402252419503654075450969189956219268681443692977909151989576078633675078104778122776239369324419257385 := rfl
  have hBridge21 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0) = N3.frac (289546434615573950430426645470240347189566658506839934783414556525229486181528932987992427031318522220544016861754163744298558628222089924) (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (289546434615573950430426645470240347189566658506839934783414556525229486181528932987992427031318522220544016861754163744298558628222089924 : Int) * (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) = (579092869231147900860853290940480694379133317013679869566829113050458972363057865975984854062637044441088033723508327488597117256444179848 : Int) * 1 * 4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) = N3.frac (579092869231147900860853290940480694379133317013679869566829113050458972363057865975984854062637044441088033723508327488597117256444179848) (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (65591748693165238631036585308808926211480745758004647081859464455375407324737877256336579408233715941467981405061145100200135771311241786751232410237319134403539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148051175427 : Int) * (110902750430045030459190009315519568302658711216546530605893602725696703088938581099232874525792751384707601941620704665470593101249521 : Int) * (65591748693165238631036585308808926211480745758004647081859464455375407324737877256336579408233715941467981405061145100200135771311241786751232410237319134403539 : Int) = (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * 2347074430979 * 27946173256127175742478724995918537803028469467344406062712417228276800262467556173487366531614246296832450379710444963802707420637014575608322374641 := rfl
  have hBridge31 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) = N3.frac (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467) (65591748693165238631036585308808926211480745758004647081859464455375407324737877256336579408233715941467981405061145100200135771311241786751232410237319134403539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2347074430979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (148051175427 : Int) * (148051175427 : Int) * (5508758384555396634898441 : Int) = (21919150545316328632329 : Int) * 2347074430979 * 2347074430979 := rfl
  have hBridge36 : (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) = N3.frac (21919150545316328632329) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G021082P00LogY ^ 2) = (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogY) := pow_two q11EdgeS003G021082P00LogY
  have hBridge38 : (q11EdgeS003G021082P00LogY ^ 2) = N3.frac (21919150545316328632329) (5508758384555396634898441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5508758384555396634898441 - (21919150545316328632329 : Int) * 1) * (5508758384555396634898441 : Int) = (5486839234010080306266112 : Int) * 1 * 5508758384555396634898441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2)) = N3.frac (5486839234010080306266112) (5508758384555396634898441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (65591748693165238631036585308808926211480745758004647081859464455375407324737877256336579408233715941467981405061145100200135771311241786751232410237319134403539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5508758384555396634898441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (65330761495366386501372794852949266999667600646973413865155091745639356658548226554906666783674444105206377391214130248989055668460681705475592067784927501877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5486839234010080306266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * 5508758384555396634898441 * (65330761495366386501372794852949266999667600646973413865155091745639356658548226554906666783674444105206377391214130248989055668460681705475592067784927501877248 : Int) = (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * 65591748693165238631036585308808926211480745758004647081859464455375407324737877256336579408233715941467981405061145100200135771311241786751232410237319134403539 * (5486839234010080306266112 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))) = N3.frac (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467) (65330761495366386501372794852949266999667600646973413865155091745639356658548226554906666783674444105206377391214130248989055668460681705475592067784927501877248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (65330761495366386501372794852949266999667600646973413865155091745639356658548226554906666783674444105206377391214130248989055668460681705475592067784927501877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * (32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 : Int) = (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * 1 * 65330761495366386501372794852949266999667600646973413865155091745639356658548226554906666783674444105206377391214130248989055668460681705475592067784927501877248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2)))) = N3.frac (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467) (32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G021082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G021082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G021082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G021082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((311890700801 : Int) * 1099511627776 - (1247562803203 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G021082P00LogUp - q11EdgeS003G021082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1247562803203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1247562803203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1247562803203 : Int) = (1 : Int) * 1099511627776 * (1247562803203 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G021082P00LogUp - q11EdgeS003G021082P00LogDown) / q11EdgeS003G021082P00LogDown) = N3.frac (1) (1247562803203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((579092869231147900860853290940480694379133317013679869566829113050458972363057865975984854062637044441088033723508327488597117256444179848 : Int) * 32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 - (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * 4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915) * (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) = (1588694737516459253965436550991859294870434312791759717854205033688298587883511182951987472597650482743812121276141889054865765014897679575643909162976382310475693 : Int) * 4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 * 32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) = N3.frac (1588694737516459253965436550991859294870434312791759717854205033688298587883511182951987472597650482743812121276141889054865765014897679575643909162976382310475693) (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G021082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1588694737516459253965436550991859294870434312791759717854205033688298587883511182951987472597650482743812121276141889054865765014897679575643909162976382310475693 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240) * (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 : Int) = (1814171838211081168755314995497698698798092228260683739063616073121850957089798245401699465478087907090824209996534415266858127567401875427696389473284148252302528830066706150941 : Int) * 12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogK : Rat) * L2.lo)) = N3.frac (1814171838211081168755314995497698698798092228260683739063616073121850957089798245401699465478087907090824209996534415266858127567401875427696389473284148252302528830066706150941) (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((579092869231147900860853290940480694379133317013679869566829113050458972363057865975984854062637044441088033723508327488597117256444179848 : Int) * 32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 + (16419282559255396496023098433497751800428233484830662987841378377239167949815978653550992801543622071502342340159372759122944128742828806470720467 : Int) * 4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915) * (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) = (1588694737516471896813007177647161232656228106060646047593988353298799225744861657111308830901213717008269309865136945858467687731922204242623041141157364765235283 : Int) * 4584122498033054169176879955956263209464890750337844330553901962654971312354500923090700498563093730345494256089817498609156176528618529915 * 32665380747683193250686397426474633499833800323486706932577545872819678329274113277453333391837222052603188695607065124494527834230340852737796033892463750938624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) = N3.frac (1588694737516471896813007177647161232656228106060646047593988353298799225744861657111308830901213717008269309865136945858467687731922204242623041141157364765235283) (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1247562803203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1588694737516471896813007177647161232656228106060646047593988353298799225744861657111308830901213717008269309865136945858467687731922204242623041141157364765235283 : Int) * 1247562803203 + (1 : Int) * 12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240) * (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) = (1588694737526552488792480991142770141789104942356848135751640291782443653262195834451919791399428818388395713738118214651228834609431248089968612670908160367073363 : Int) * 12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 * 1247562803203 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogUp - q11EdgeS003G021082P00LogDown) / q11EdgeS003G021082P00LogDown)) = N3.frac (1588694737526552488792480991142770141789104942356848135751640291782443653262195834451919791399428818388395713738118214651228834609431248089968612670908160367073363) (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G021082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1588694737526552488792480991142770141789104942356848135751640291782443653262195834451919791399428818388395713738118214651228834609431248089968612670908160367073363 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240) * (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 : Int) = (1814171838212043734640114646007211305010870239161512471143342033313885662224835606720478788208659596970072129000373048477695255719309892458430021555297196473242715611577745607139 : Int) * 12576171587858029401514263009192733897436013124542382169042355161035576156770533611819533355857330490252227647808720072930393216178681228304051473048598544111370240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogUp - q11EdgeS003G021082P00LogDown) / q11EdgeS003G021082P00LogDown)) + ((q11EdgeS003G021082P00LogK : Rat) * L2.hi)) = N3.frac (1814171838212043734640114646007211305010870239161512471143342033313885662224835606720478788208659596970072129000373048477695255719309892458430021555297196473242715611577745607139) (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1663143438139 : Int) * 1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 ≤ (1814171838211081168755314995497698698798092228260683739063616073121850957089798245401699465478087907090824209996534415266858127567401875427696389473284148252302528830066706150941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64918484719698102109374613290336600266795763422371179087593654811912129419542561726659985648080750485583180775465331833402239008381073005123874178796586811812970683810464137216 rfl
  have hInt114 : (1814171838211081168755314995497698698798092228260683739063616073121850957089798245401699465478087907090824209996534415266858127567401875427696389473284148252302528830066706150941 : Int) * 1099511627776 < ((1663143438139 : Int)+1) * 1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134438699486122878107058245099778555662389448192464766904147064128400843294932460762843241190730216983844657341058417797563300559440546820625663579896969412187029316189535862783 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogK : Rat) * L2.lo))) = N3.frac (1663143438139) 1099511627776 := root129_rdn_cert (1663143438139 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1663143438140 : Int)-1) * 1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 < (1814171838212043734640114646007211305010870239161512471143342033313885662224835606720478788208659596970072129000373048477695255719309892458430021555297196473242715611577745607139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123270867557407529459488042693977976776467079792051477836249847321027163606453734548375803843025057056803174858009509754900644694647102967986454456322244084494424081835296292863 rfl
  have hInt118 : (1814171838212043734640114646007211305010870239161512471143342033313885662224835606720478788208659596970072129000373048477695255719309892458430021555297196473242715611577745607139 : Int) * 1099511627776 ≤ (1663143438140 : Int) * 1199357184205820980216432858390115155929185211614835945991740718940312972714475022489503226838810967469427838116523749630965539567821619825749537758693556224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76086316648413450756944815696137179152718131822784468155490871619285809108021287941127422995785910412624663258514239876064894873174516857763083302371312139505575918164703707136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogUp - q11EdgeS003G021082P00LogDown) / q11EdgeS003G021082P00LogDown)) + ((q11EdgeS003G021082P00LogK : Rat) * L2.hi))) = N3.frac (1663143438140) 1099511627776 := root129_rup_cert (1663143438140 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G021082P00LogPositive.lo = N3.frac (1663143438139) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G021082P00LogPositive.hi = N3.frac (415785859535) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1663143438139 : Int) * 1099511627776 = (1663143438139 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogK : Rat) * L2.lo))) = q11EdgeS003G021082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1663143438140 : Int) * 274877906944 = (415785859535 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P00LogY * q11EdgeS003G021082P00LogP6) / ((1 : Rat) - (q11EdgeS003G021082P00LogY ^ 2))))) + ((q11EdgeS003G021082P00LogUp - q11EdgeS003G021082P00LogDown) / q11EdgeS003G021082P00LogDown)) + ((q11EdgeS003G021082P00LogK : Rat) * L2.hi))) = q11EdgeS003G021082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G021082P00LogValue : QI := ⟨((1663143438139 : Rat) / 1099511627776), ((415785859535 : Rat) / 274877906944)⟩
theorem q11EdgeS003G021082P00LogValue_exact : logI q11EdgeS003G021082P00LogArgument = q11EdgeS003G021082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P00LogArgument q11EdgeS003G021082P00LogK q11EdgeS003G021082P00LogPositive q11EdgeS003G021082P00LogValue q11EdgeS003G021082P00LogK_exact q11EdgeS003G021082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P00LogArgument = N3.frac (117989447579709301464386768597075680171770241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (117989447579709301464386768597075680171770241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117989447579709301464386768597075680171770240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P00LogPositive.lo = N3.frac (1663143438139) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082P00LogPositive.hi = N3.frac (415785859535) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G021082P00LogValue.lo = N3.frac (1663143438139) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082P00LogValue.hi = N3.frac (415785859535) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1663143438139 : Int) * 1099511627776 = (1663143438139 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082P00LogPositive.lo = q11EdgeS003G021082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (415785859535 : Int) * 274877906944 = (415785859535 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G021082P00LogPositive.hi = q11EdgeS003G021082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P00AtanMagnitude : Rat := ((10742496344943687460671 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082P00AtanReduced : Rat := ((1608794535850000000000 : Rat) / 10742496344943687460671)
def q11EdgeS003G021082P00AtanRatio : Rat := ((-4307318201543687460671 : Rat) / 44578779915624749842684)
def q11EdgeS003G021082P00AtanDown : Rat := ((-106237686543 : Rat) / 1099511627776)
def q11EdgeS003G021082P00AtanUp : Rat := ((-53118843271 : Rat) / 549755813888)
def q11EdgeS003G021082P00AtanIndex : Nat := 1
theorem q11EdgeS003G021082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P00AtanArgument = q11EdgeS003G021082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P00AtanArgument = N3.frac (10742496344943687460671) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (10742496344943687460671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10742496344943687460671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P00AtanMagnitude = N3.frac (10742496344943687460671) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10742496344943687460671 : Int) * 1608794535850000000000 = (10742496344943687460671 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P00AtanArgument = q11EdgeS003G021082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P00AtanMagnitude = q11EdgeS003G021082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P00AtanMagnitude = N3.frac (10742496344943687460671) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (10742496344943687460671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9133701809093687460670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (10742496344943687460671 : Int) = (1608794535850000000000 : Int) * 1 * (10742496344943687460671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P00AtanMagnitude) = N3.frac (1608794535850000000000) (10742496344943687460671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P00AtanReduced = N3.frac (1608794535850000000000) (10742496344943687460671) := rfl
  have hInt14 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 10742496344943687460671 = (1608794535850000000000 : Int) * 10742496344943687460671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P00AtanMagnitude) = q11EdgeS003G021082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P00AtanIndex_exact : atIdx q11EdgeS003G021082P00AtanReduced = q11EdgeS003G021082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P00AtanReduced = N3.frac (1608794535850000000000) (10742496344943687460671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10742496344943687460671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10742496344943687460670 rfl
  have hInt12 : (1 : Int) * 10742496344943687460671 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2127859941856312539329 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10742496344943687460671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10742496344943687460670 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1608794535850000000000 : Int) * 8 < (3 : Int) * 10742496344943687460671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19357132748031062382012 rfl
  have hBridge25 : q11EdgeS003G021082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P00AtanIndex]
theorem q11EdgeS003G021082P00AtanRatio_exact : (q11EdgeS003G021082P00AtanReduced - (q11EdgeS003G021082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P00AtanReduced * ((q11EdgeS003G021082P00AtanIndex : Rat) / 4)) = q11EdgeS003G021082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P00AtanReduced = N3.frac (1608794535850000000000) (10742496344943687460671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42969985379774749842684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (1 : Int) * 10742496344943687460671) * (42969985379774749842684 : Int) = (-4307318201543687460671 : Int) * 10742496344943687460671 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P00AtanReduced - ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4307318201543687460671) (42969985379774749842684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (1 : Int) * (10742496344943687460671 : Int) = (402198633962500000000 : Int) * 10742496344943687460671 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P00AtanReduced * ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (402198633962500000000) (10742496344943687460671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10742496344943687460671 + (402198633962500000000 : Int) * 1) * (10742496344943687460671 : Int) = (11144694978906187460671 : Int) * 1 * 10742496344943687460671 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P00AtanReduced * ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11144694978906187460671) (10742496344943687460671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42969985379774749842684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10742496344943687460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44578779915624749842684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11144694978906187460671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4307318201543687460671 : Int) * 10742496344943687460671 * (44578779915624749842684 : Int) = (-4307318201543687460671 : Int) * 42969985379774749842684 * (11144694978906187460671 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P00AtanReduced - ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P00AtanReduced * ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4307318201543687460671) (44578779915624749842684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P00AtanRatio = N3.frac (-4307318201543687460671) (44578779915624749842684) := rfl
  have hInt35 : (44578779915624749842684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44578779915624749842684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4307318201543687460671 : Int) * 44578779915624749842684 = (-4307318201543687460671 : Int) * 44578779915624749842684 := rfl
  have hBridge38 : ((q11EdgeS003G021082P00AtanReduced - ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P00AtanReduced * ((q11EdgeS003G021082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P00AtanDown_exact : rdn q11EdgeS003G021082P00AtanRatio = q11EdgeS003G021082P00AtanDown := by
  have hBridge1 : q11EdgeS003G021082P00AtanRatio = N3.frac (-4307318201543687460671) (44578779915624749842684) := rfl
  have hInt2 : 0 < (44578779915624749842684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-106237686543 : Int) * 44578779915624749842684 ≤ (-4307318201543687460671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17033525940080162603716 rfl
  have hInt4 : (-4307318201543687460671 : Int) * 1099511627776 < ((-106237686543 : Int)+1) * 44578779915624749842684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27545253975544587238967 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P00AtanRatio) = N3.frac (-106237686543) 1099511627776 := root129_rdn_cert (-106237686543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106237686543 : Int) * 1099511627776 = (-106237686543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P00AtanRatio) = q11EdgeS003G021082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P00AtanUp_exact : rup q11EdgeS003G021082P00AtanRatio = q11EdgeS003G021082P00AtanUp := by
  have hBridge1 : q11EdgeS003G021082P00AtanRatio = N3.frac (-4307318201543687460671) (44578779915624749842684) := rfl
  have hInt2 : 0 < (44578779915624749842684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-106237686542 : Int)-1) * 44578779915624749842684 < (-4307318201543687460671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17033525940080162603715 rfl
  have hInt4 : (-4307318201543687460671 : Int) * 1099511627776 ≤ (-106237686542 : Int) * 44578779915624749842684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27545253975544587238968 rfl
  have hBridge5 : (rup q11EdgeS003G021082P00AtanRatio) = N3.frac (-106237686542) 1099511627776 := root129_rup_cert (-106237686542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P00AtanUp = N3.frac (-53118843271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106237686542 : Int) * 549755813888 = (-53118843271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P00AtanRatio) = q11EdgeS003G021082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P00AtanH0 : Rat := ((991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G021082P00AtanH1 : Rat := ((817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G021082P00AtanH2 : Rat := ((135146527579623767024789722519103535069100967710218448194891451850702927357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G021082P00AtanH3 : Rat := ((15960673624972621919939216264546102841961535411271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G021082P00AtanH4 : Rat := ((13196606001382842412150295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P00AtanP1 : Rat := ((11286446042008723290849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082P00AtanP2 : Rat := ((127383864259174375666951897835119236247140801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082P00AtanP3 : Rat := ((1437711110583735100931492671521120682301713505807538194451777830049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082P00AtanP4 : Rat := ((16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082P00AtanP5 : Rat := ((183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082P00AtanP6 : Rat := ((2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082P00AtanH6_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 6 0 = q11EdgeS003G021082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P00AtanH5_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 5 1 = q11EdgeS003G021082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11286446042008723290849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH6)) = q11EdgeS003G021082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P00AtanDown ^ 2) 5 0 q11EdgeS003G021082P00AtanH6 q11EdgeS003G021082P00AtanH5 q11EdgeS003G021082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17d88116b0093692 : q11EdgeS003G021082P00AtanH4 = N3.frac (13196606001382842412150295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanH4_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 4 2 = q11EdgeS003G021082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH4 = N3.frac (13196606001382842412150295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17d88116b0093692
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11286446042008723290849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11286446042008723290849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH5) = N3.frac (-11286446042008723290849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11286446042008723290849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13196606001382842412150295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH5)) = N3.frac (13196606001382842412150295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13196606001382842412150295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13196606001382842412150295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH5)) = q11EdgeS003G021082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P00AtanDown ^ 2) 4 1 q11EdgeS003G021082P00AtanH5 q11EdgeS003G021082P00AtanH4 q11EdgeS003G021082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8fb6d7d16fa7f4b2 : q11EdgeS003G021082P00AtanH3 = N3.frac (15960673624972621919939216264546102841961535411271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanH3_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 3 3 = q11EdgeS003G021082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH3 = N3.frac (15960673624972621919939216264546102841961535411271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fb6d7d16fa7f4b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P00AtanH4 = N3.frac (13196606001382842412150295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17d88116b0093692
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11286446042008723290849 : Int) * (13196606001382842412150295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16549197952472882900188127904715767750531794495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH4) = N3.frac (-16549197952472882900188127904715767750531794495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16549197952472882900188127904715767750531794495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15960673624972621919939216264546102841961535411271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH4)) = N3.frac (15960673624972621919939216264546102841961535411271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15960673624972621919939216264546102841961535411271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15960673624972621919939216264546102841961535411271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH4)) = q11EdgeS003G021082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P00AtanDown ^ 2) 3 2 q11EdgeS003G021082P00AtanH4 q11EdgeS003G021082P00AtanH3 q11EdgeS003G021082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_026cad9531b646d4 : q11EdgeS003G021082P00AtanH2 = N3.frac (135146527579623767024789722519103535069100967710218448194891451850702927357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanH2_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 2 4 = q11EdgeS003G021082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH2 = N3.frac (135146527579623767024789722519103535069100967710218448194891451850702927357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_026cad9531b646d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P00AtanH3 = N3.frac (15960673624972621919939216264546102841961535411271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fb6d7d16fa7f4b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11286446042008723290849 : Int) * (15960673624972621919939216264546102841961535411271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-180139281662365270624837007620238129923058469840842316094445129765759079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH3) = N3.frac (-180139281662365270624837007620238129923058469840842316094445129765759079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-180139281662365270624837007620238129923058469840842316094445129765759079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135146527579623767024789722519103535069100967710218448194891451850702927357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH3)) = N3.frac (135146527579623767024789722519103535069100967710218448194891451850702927357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135146527579623767024789722519103535069100967710218448194891451850702927357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135146527579623767024789722519103535069100967710218448194891451850702927357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH3)) = q11EdgeS003G021082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P00AtanDown ^ 2) 2 3 q11EdgeS003G021082P00AtanH3 q11EdgeS003G021082P00AtanH2 q11EdgeS003G021082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03f1b06b465f54ac : q11EdgeS003G021082P00AtanH1 = N3.frac (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanH1_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 1 5 = q11EdgeS003G021082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH1 = N3.frac (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03f1b06b465f54ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P00AtanH2 = N3.frac (135146527579623767024789722519103535069100967710218448194891451850702927357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_026cad9531b646d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11286446042008723290849 : Int) * (135146527579623767024789722519103535069100967710218448194891451850702927357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1525323991292267427653377537733764618911462958606516646638898264432929106556703731954430829856093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH2) = N3.frac (-1525323991292267427653377537733764618911462958606516646638898264432929106556703731954430829856093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1525323991292267427653377537733764618911462958606516646638898264432929106556703731954430829856093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH2)) = N3.frac (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH2)) = q11EdgeS003G021082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P00AtanDown ^ 2) 1 4 q11EdgeS003G021082P00AtanH2 q11EdgeS003G021082P00AtanH1 q11EdgeS003G021082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c35cb78af34d405 : q11EdgeS003G021082P00AtanH0 = N3.frac (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanH0_exact : hsum (-q11EdgeS003G021082P00AtanDown ^ 2) 0 6 = q11EdgeS003G021082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge8 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (-11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P00AtanH0 = N3.frac (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c35cb78af34d405
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P00AtanH1 = N3.frac (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03f1b06b465f54ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11286446042008723290849 : Int) * (817779036855673579439123224262076270265306852231491766489694324218255807105876500562977110981013481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3076606324585807640097790675164080489804261185663248172573148902239745464534965218226897195873246500453836444770517645123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH1) = N3.frac (-3076606324585807640097790675164080489804261185663248172573148902239745464534965218226897195873246500453836444770517645123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3076606324585807640097790675164080489804261185663248172573148902239745464534965218226897195873246500453836444770517645123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH1)) = N3.frac (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P00AtanDown ^ 2)) * q11EdgeS003G021082P00AtanH1)) = q11EdgeS003G021082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P00AtanDown ^ 2) 0 5 q11EdgeS003G021082P00AtanH1 q11EdgeS003G021082P00AtanH0 q11EdgeS003G021082P00AtanH1_exact hBridge33
theorem q11EdgeS003G021082P00AtanP0_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_28894c2fb2a4d389 : q11EdgeS003G021082P00AtanP1 = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanP1_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP1 = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28894c2fb2a4d389
  have hBridge2 : q11EdgeS003G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge10 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11286446042008723290849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00AtanP0 * (q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11286446042008723290849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11286446042008723290849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P00AtanP0 * (q11EdgeS003G021082P00AtanDown ^ 2)) = q11EdgeS003G021082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00AtanDown ^ 2) 0 q11EdgeS003G021082P00AtanP0 q11EdgeS003G021082P00AtanP1 q11EdgeS003G021082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6c4f162a1ac800d : q11EdgeS003G021082P00AtanP2 = N3.frac (127383864259174375666951897835119236247140801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanP2_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP2 = N3.frac (127383864259174375666951897835119236247140801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6c4f162a1ac800d
  have hBridge2 : q11EdgeS003G021082P00AtanP1 = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28894c2fb2a4d389
  have hBridge3 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge10 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11286446042008723290849 : Int) * (11286446042008723290849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (127383864259174375666951897835119236247140801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00AtanP1 * (q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (127383864259174375666951897835119236247140801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127383864259174375666951897835119236247140801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (127383864259174375666951897835119236247140801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P00AtanP1 * (q11EdgeS003G021082P00AtanDown ^ 2)) = q11EdgeS003G021082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00AtanDown ^ 2) 1 q11EdgeS003G021082P00AtanP1 q11EdgeS003G021082P00AtanP2 q11EdgeS003G021082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c683f73a8356ba : q11EdgeS003G021082P00AtanP3 = N3.frac (1437711110583735100931492671521120682301713505807538194451777830049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanP3_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP3 = N3.frac (1437711110583735100931492671521120682301713505807538194451777830049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c683f73a8356ba
  have hBridge2 : q11EdgeS003G021082P00AtanP2 = N3.frac (127383864259174375666951897835119236247140801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6c4f162a1ac800d
  have hBridge3 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge10 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127383864259174375666951897835119236247140801 : Int) * (11286446042008723290849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1437711110583735100931492671521120682301713505807538194451777830049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00AtanP2 * (q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (1437711110583735100931492671521120682301713505807538194451777830049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1437711110583735100931492671521120682301713505807538194451777830049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1437711110583735100931492671521120682301713505807538194451777830049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P00AtanP2 * (q11EdgeS003G021082P00AtanDown ^ 2)) = q11EdgeS003G021082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00AtanDown ^ 2) 2 q11EdgeS003G021082P00AtanP2 q11EdgeS003G021082P00AtanP3 q11EdgeS003G021082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe1106e23dfbd20f : q11EdgeS003G021082P00AtanP4 = N3.frac (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanP4_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP4 = N3.frac (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe1106e23dfbd20f
  have hBridge2 : q11EdgeS003G021082P00AtanP3 = N3.frac (1437711110583735100931492671521120682301713505807538194451777830049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c683f73a8356ba
  have hBridge3 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge10 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1437711110583735100931492671521120682301713505807538194451777830049 : Int) * (11286446042008723290849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00AtanP3 * (q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P00AtanP3 * (q11EdgeS003G021082P00AtanDown ^ 2)) = q11EdgeS003G021082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00AtanDown ^ 2) 3 q11EdgeS003G021082P00AtanP3 q11EdgeS003G021082P00AtanP4 q11EdgeS003G021082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cba86cd1bc2f0de : q11EdgeS003G021082P00AtanP5 = N3.frac (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanP5_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP5 = N3.frac (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cba86cd1bc2f0de
  have hBridge2 : q11EdgeS003G021082P00AtanP4 = N3.frac (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe1106e23dfbd20f
  have hBridge3 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge10 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16226648873599762911659176699095754425565904602397580642216324856106763892174647518921601 : Int) * (11286446042008723290849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00AtanP4 * (q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P00AtanP4 * (q11EdgeS003G021082P00AtanDown ^ 2)) = q11EdgeS003G021082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00AtanDown ^ 2) 4 q11EdgeS003G021082P00AtanP4 q11EdgeS003G021082P00AtanP5 q11EdgeS003G021082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_42e9c0ce0da43cce : q11EdgeS003G021082P00AtanP6 = N3.frac (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanP6_exact : (q11EdgeS003G021082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P00AtanP6 = N3.frac (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42e9c0ce0da43cce
  have hBridge2 : q11EdgeS003G021082P00AtanP5 = N3.frac (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cba86cd1bc2f0de
  have hBridge3 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106237686543 : Int) * (-106237686543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11286446042008723290849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P00AtanDown ^ 2) = (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanDown) := pow_two q11EdgeS003G021082P00AtanDown
  have hBridge10 : (q11EdgeS003G021082P00AtanDown ^ 2) = N3.frac (11286446042008723290849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183141196954505352184063119477983748606938383631035048056982759578668390069958752637905434440164851356351729249 : Int) * (11286446042008723290849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P00AtanP5 * (q11EdgeS003G021082P00AtanDown ^ 2)) = N3.frac (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P00AtanP5 * (q11EdgeS003G021082P00AtanDown ^ 2)) = q11EdgeS003G021082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P00AtanDown ^ 2) 5 q11EdgeS003G021082P00AtanP5 q11EdgeS003G021082P00AtanP6 q11EdgeS003G021082P00AtanP5_exact hBridge19
def q11EdgeS003G021082P00AtanSeries : QI := ⟨((-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663 : Rat) / (5005 * 2 ^ 520)), ((-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G021082P00AtanShifted : QI := ⟨((243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961 : Rat) / (477313995361328125 * 2 ^ 520)), ((243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G021082P00AtanPositive : QI := ⟨((2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G021082P00AtanValue : QI := ⟨((781830427271 : Rat) / 549755813888), ((97728803409 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_1721e62c869f2cf1 : q11EdgeS003G021082P00AtanSeries.lo = N3.frac (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_745c515e6950e066 : q11EdgeS003G021082P00AtanSeries.hi = N3.frac (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanSeries_exact : atser q11EdgeS003G021082P00AtanRatio = q11EdgeS003G021082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P00AtanRatio q11EdgeS003G021082P00AtanDown q11EdgeS003G021082P00AtanUp q11EdgeS003G021082P00AtanH0 q11EdgeS003G021082P00AtanP6 q11EdgeS003G021082P00AtanSeries
    q11EdgeS003G021082P00AtanDown_exact q11EdgeS003G021082P00AtanUp_exact q11EdgeS003G021082P00AtanH0_exact q11EdgeS003G021082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P00AtanDown = N3.frac (-106237686543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P00AtanUp = N3.frac (-53118843271) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082P00AtanH0 = N3.frac (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c35cb78af34d405
  have hBridge7 : q11EdgeS003G021082P00AtanP6 = N3.frac (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42e9c0ce0da43cce
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-106237686543 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106237686542 rfl
  have hBridge11 : q11EdgeS003G021082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-106237686543 : Int) * (991089596738873999377431090545995491127132469053587804267230703365909589011948894714186563816979818602368884764737267304637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-105291065914372770968632301346008119710255637009752709019269693270852917949529383758181061742010567589635465936892646103660428096399891 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanH0) = N3.frac (-105291065914372770968632301346008119710255637009752709019269693270852917949529383758181061742010567589635465936892646103660428096399891) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P00AtanDown) = N3.frac (106237686543) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-106237686543) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (106237686543 : Int) * (2067013237495916980153103393518491545578883422961566728605848316736013191672781431876047683364182767505193565628119990735783127342401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) = N3.frac (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) / (13 : Rat)) = N3.frac (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-105291065914372770968632301346008119710255637009752709019269693270852917949529383758181061742010567589635465936892646103660428096399891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanH0) - (((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) / (13 : Rat))) = N3.frac (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-105291065914372770968632301346008119710255637009752709019269693270852917949529383758181061742010567589635465936892646103660428096399891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (219594704405322842379856550469287082693405014568529814849806064870004750336445931584598262214965364567579000149740710482180191816230250071009743 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1654758146062119066537494608747160289314182484252769329503601114099841048388758258139245899715393077093240023011293896247211708905402371128642358409225865797553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanH0) + (((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) / (13 : Rat))) = N3.frac (-1654758146062119066537494608747160289314182484252769329503601114099841048388758258139245899715393077093240023011293896247211708905402371128642358409225865797553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-53118843271 : Int) * 1099511627776 - (-106237686543 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G021082P00AtanUp - q11EdgeS003G021082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1654758146062119066537494608747160289314182484252769329503601114099841048388758258139245899715393077093240023011293896247211708905402371128642358409225865797553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanH0) + (((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P00AtanUp - q11EdgeS003G021082P00AtanDown)) = N3.frac (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P00AtanSeries.lo = N3.frac (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1721e62c869f2cf1
  have hBridge53 : q11EdgeS003G021082P00AtanSeries.hi = N3.frac (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_745c515e6950e066
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanH0) - (((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) / (13 : Rat))) = q11EdgeS003G021082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P00AtanDown * q11EdgeS003G021082P00AtanH0) + (((-q11EdgeS003G021082P00AtanDown) * q11EdgeS003G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P00AtanUp - q11EdgeS003G021082P00AtanDown)) = q11EdgeS003G021082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_508f84b230d9f3f1 : q11EdgeS003G021082P00AtanShifted.lo = N3.frac (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d49841766a1efd67 : q11EdgeS003G021082P00AtanShifted.hi = N3.frac (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanShifted_exact : atanS q11EdgeS003G021082P00AtanReduced = q11EdgeS003G021082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P00AtanReduced q11EdgeS003G021082P00AtanRatio q11EdgeS003G021082P00AtanIndex q11EdgeS003G021082P00AtanSeries q11EdgeS003G021082P00AtanShifted
    q11EdgeS003G021082P00AtanIndex_exact q11EdgeS003G021082P00AtanRatio_exact q11EdgeS003G021082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P00AtanSeries.lo = N3.frac (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1721e62c869f2cf1
  have hBridge9 : q11EdgeS003G021082P00AtanSeries.hi = N3.frac (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_745c515e6950e066
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1654758146062288154459886707335792778858043835306443251364818882057275399058708161797004963082713217755145546342010932077327009252473649876340855701780543299663 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P00AtanSeries.lo) = N3.frac (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1654758146046494715043163067629095395179067686892497595799562933489790967805833272586452972786690945047407245695638962456949068757810654010367520541267883466673 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P00AtanSeries.hi) = N3.frac (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P00AtanShifted.lo = N3.frac (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508f84b230d9f3f1
  have hBridge21 : q11EdgeS003G021082P00AtanShifted.hi = N3.frac (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d49841766a1efd67
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P00AtanSeries.lo) = q11EdgeS003G021082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P00AtanSeries.hi) = q11EdgeS003G021082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a73020b7cabd5a89 : q11EdgeS003G021082P00AtanPositive.lo = N3.frac (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee3574f681c07a19 : q11EdgeS003G021082P00AtanPositive.hi = N3.frac (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P00AtanPositive_exact : atanP q11EdgeS003G021082P00AtanMagnitude = q11EdgeS003G021082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P00AtanMagnitude q11EdgeS003G021082P00AtanReduced q11EdgeS003G021082P00AtanShifted q11EdgeS003G021082P00AtanPositive
    q11EdgeS003G021082P00AtanReduced_exact q11EdgeS003G021082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P00AtanMagnitude = N3.frac (10742496344943687460671) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (10742496344943687460671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9133701809093687460670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P00AtanShifted.lo = N3.frac (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508f84b230d9f3f1
  have hBridge24 : q11EdgeS003G021082P00AtanShifted.hi = N3.frac (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d49841766a1efd67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (243546348559865774627689176801408509842319854012676154774762584626361243243593697672517327381725665295059666704825543035461363510649652708870630986674989832561918246041549087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P00AtanShifted.hi) = N3.frac (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (243546348558359594870467768720768567167448355722294911200840477669430922997193419693260160144546143615313829336062329909465793467736467821895425497473325705662968335725364961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P00AtanShifted.lo) = N3.frac (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P00AtanPositive.lo = N3.frac (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a73020b7cabd5a89
  have hBridge46 : q11EdgeS003G021082P00AtanPositive.hi = N3.frac (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee3574f681c07a19
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P00AtanShifted.hi) = q11EdgeS003G021082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P00AtanShifted.lo) = q11EdgeS003G021082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P00AtanValue_exact : atanI q11EdgeS003G021082P00AtanArgument = q11EdgeS003G021082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P00AtanArgument q11EdgeS003G021082P00AtanMagnitude q11EdgeS003G021082P00AtanPositive q11EdgeS003G021082P00AtanValue
    q11EdgeS003G021082P00AtanMagnitude_exact q11EdgeS003G021082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P00AtanArgument = N3.frac (10742496344943687460671) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (10742496344943687460671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10742496344943687460671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P00AtanPositive.lo = N3.frac (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a73020b7cabd5a89
  have hBridge10 : q11EdgeS003G021082P00AtanPositive.hi = N3.frac (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee3574f681c07a19
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1563660854542 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1476939104282804701362271453266141324676565778250442979971949638416717626339166424690068888507243232750197210082978533448778239352843026397944704129806929430328577462766665728 rfl
  have hInt13 : (2329939537935744995369307337405857985372061569757537907212768785003929551665817597061772222362706262647904425072713689676786327095987246780807565899837781738936406168641341153 : Int) * 1099511627776 < ((1563660854542 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161392894969214304579329989996072051007863565794110947164437691315397338761373190029007792701871797903821575322865282091334997548372612825246223928675758569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P00AtanPositive.lo) = N3.frac (1563660854542) 1099511627776 := root129_rdn_cert (1563660854542 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1563660854544 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1494669270623382001675332410601914658264554361245258288522029746480854363039461558741223472907275070965177160762674979445471922618841104202065478943409531779257458715938258943 rfl
  have hInt17 : (2329939537937251175134720405482758023076641075264230217665113038681082641547899811689689964425388482401245645847522477956051991065929650745483337573545524061951310719249938719 : Int) * 1099511627776 ≤ (1563660854544 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143662728628637004266269032660298717419874982799295638614357583251260602061078055977853208301839959688841624643168836094641314282374535021125449115073156220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G021082P00AtanPositive.hi) = N3.frac (1563660854544) 1099511627776 := root129_rup_cert (1563660854544 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P00AtanValue.lo = N3.frac (781830427271) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G021082P00AtanValue.hi = N3.frac (97728803409) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1563660854542 : Int) * 549755813888 = (781830427271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P00AtanPositive.lo) = q11EdgeS003G021082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1563660854544 : Int) * 68719476736 = (97728803409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P00AtanPositive.hi) = q11EdgeS003G021082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P00 : EV := ⟨⟨((-17785600019 : Rat) / 274877906944), ((-35571200037 : Rat) / 549755813888)⟩, ⟨((1663143438139 : Rat) / 2199023255552), ((415785859535 : Rat) / 549755813888)⟩, ⟨((781830427271 : Rat) / 549755813888), ((97728803409 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G021082P00AtU_exact : edge q11EdgeS003G021082P00U q11EdgeS003G021082Y = q11EdgeS003G021082P00 := by
  refine q11Edge082_exact q11EdgeS003G021082P00U q11EdgeS003G021082Y q11EdgeS003G021082P00LogArgument q11EdgeS003G021082P00AtanArgument q11EdgeS003G021082P00LogValue q11EdgeS003G021082P00AtanValue q11EdgeS003G021082P00
    q11EdgeS003G021082P00LogArgument_exact q11EdgeS003G021082P00AtanArgument_exact q11EdgeS003G021082P00LogValue_exact q11EdgeS003G021082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P00U = N3.frac (10742496344943687460671) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (10742496344943687460671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10742496344943687460671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P00LogValue.lo = N3.frac (1663143438139) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082P00LogValue.hi = N3.frac (415785859535) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1663143438139 : Int) * (2199023255552 : Int) = (1663143438139 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) = N3.frac (1663143438139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (415785859535 : Int) * (549755813888 : Int) = (415785859535 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) = N3.frac (415785859535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P00AtanValue.lo = N3.frac (781830427271) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G021082P00AtanValue.hi = N3.frac (97728803409) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1663143438139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-535879817413 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) - (1 : Rat)) = N3.frac (-535879817413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10742496344943687460671 : Int) * (-535879817413 : Int) * (11212181385576430849884201943040000 : Int) = (-5756686979888243102191313098464123 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5756686979888243102191313098464123) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (781830427271 : Int) * (4379758353740793300736016384 : Int) = (1965319561491961917445859375 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.lo) = N3.frac (1965319561491961917445859375) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5756686979888243102191313098464123 : Int) * 4379758353740793300736016384 + (1965319561491961917445859375 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (-725468902468820593529913098464123 : Int) * 11212181385576430849884201943040000 * 4379758353740793300736016384 := rfl
  have hBridge57 : ((q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.lo)) = N3.frac (-725468902468820593529913098464123) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((415785859535 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-133969954353 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) - (1 : Rat)) = N3.frac (-133969954353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10742496344943687460671 : Int) * (-133969954353 : Int) * (2803045346394107712471050485760000 : Int) = (-1439171744969375151461592352750863 : Int) * 5098709782749406645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1439171744969375151461592352750863) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (547469794217599162592002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (97728803409 : Int) * (547469794217599162592002048 : Int) = (245664945186809457363515625 : Int) * 1019741956549881329 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.hi) = N3.frac (245664945186809457363515625) (547469794217599162592002048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (547469794217599162592002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2803045346394107712471050485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1439171744969375151461592352750863 : Int) * 547469794217599162592002048 + (245664945186809457363515625 : Int) * 2803045346394107712471050485760000) * (2803045346394107712471050485760000 : Int) = (-181367225612910729760392352750863 : Int) * 2803045346394107712471050485760000 * 547469794217599162592002048 := rfl
  have hBridge77 : ((q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.hi)) = N3.frac (-181367225612910729760392352750863) (2803045346394107712471050485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-71142400076 : Int) * 11212181385576430849884201943040000 ≤ (-725468902468820593529913098464123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2997343519625388263616598404759552 rfl
  have hInt80 : (-725468902468820593529913098464123 : Int) * 1099511627776 < ((-71142400076 : Int)+1) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8214837865951042586267603538280447 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.lo))) = N3.frac (-71142400076) 1099511627776 := root129_rdn_cert (-71142400076 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2803045346394107712471050485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-71142400074 : Int)-1) * 2803045346394107712471050485760000 < (-181367225612910729760392352750863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2668053743033498287937241913229311 rfl
  have hInt84 : (-181367225612910729760392352750863 : Int) * 1099511627776 ≤ (-71142400074 : Int) * 2803045346394107712471050485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134991603360609424533808572530688 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.hi))) = N3.frac (-71142400074) 1099511627776 := root129_rup_cert (-71142400074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P00.g.lo = N3.frac (-17785600019) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-71142400076 : Int) * 274877906944 = (-17785600019 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.lo))) = q11EdgeS003G021082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P00.g.hi = N3.frac (-35571200037) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-71142400074 : Int) * 549755813888 = (-35571200037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P00AtanValue.hi))) = q11EdgeS003G021082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P00.l.lo = N3.frac (1663143438139) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1663143438139 : Int) * 2199023255552 = (1663143438139 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.lo) = q11EdgeS003G021082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P00.l.hi = N3.frac (415785859535) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (415785859535 : Int) * 549755813888 = (415785859535 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P00LogValue.hi) = q11EdgeS003G021082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P00.a.lo = N3.frac (781830427271) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (781830427271 : Int) * 549755813888 = (781830427271 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G021082P00AtanValue.lo = q11EdgeS003G021082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P00.a.hi = N3.frac (97728803409) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (97728803409 : Int) * 68719476736 = (97728803409 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G021082P00AtanValue.hi = q11EdgeS003G021082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P00_exact : edge (q11EdgeS003G021082X - pinnedEdge 0) q11EdgeS003G021082Y = q11EdgeS003G021082P00 := by
  rw [q11EdgeS003G021082P00U_exact]
  exact q11EdgeS003G021082P00AtU_exact

end Li2Lean.P0.Q11Data
end
