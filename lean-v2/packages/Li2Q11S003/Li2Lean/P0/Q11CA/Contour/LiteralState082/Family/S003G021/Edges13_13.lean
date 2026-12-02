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
def q11EdgeS003G021082F04U : Rat := ((34961367813003369024421 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082F04LogArgument : Rat := ((1224885459214688791308129632072871549294385241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082F04AtanArgument : Rat := ((34961367813003369024421 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082F04U_exact : q11EdgeS003G021082X + frequencyEdge 4 = q11EdgeS003G021082F04U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 2 + (9 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (34961367813003369024421 : Int) * 5098709782749406645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G021082X + frequencyEdge 4) = N3.frac (34961367813003369024421) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082F04U = N3.frac (34961367813003369024421) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34961367813003369024421 : Int) * 5098709782749406645000 = (34961367813003369024421 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X + frequencyEdge 4) = q11EdgeS003G021082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082F04LogArgument_exact : q11EdgeS003G021082F04U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082F04LogArgument := by
  have hBridge1 : q11EdgeS003G021082F04U = N3.frac (34961367813003369024421) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34961367813003369024421 : Int) * (34961367813003369024421 : Int) * (25996841448704501507676213099570156025000000 : Int) = (1222297239356107974372907132072871549294385241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082F04U * q11EdgeS003G021082F04U) = N3.frac (1222297239356107974372907132072871549294385241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04U ^ 2) = (q11EdgeS003G021082F04U * q11EdgeS003G021082F04U) := pow_two q11EdgeS003G021082F04U
  have hBridge8 : (q11EdgeS003G021082F04U ^ 2) = N3.frac (1222297239356107974372907132072871549294385241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1222297239356107974372907132072871549294385241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (1224885459214688791308129632072871549294385241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082F04U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (1224885459214688791308129632072871549294385241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082F04LogArgument = N3.frac (1224885459214688791308129632072871549294385241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1224885459214688791308129632072871549294385241 : Int) * 25996841448704501507676213099570156025000000 = (1224885459214688791308129632072871549294385241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082F04U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082F04AtanArgument_exact : q11EdgeS003G021082F04U / q11EdgeS003G021082Y = q11EdgeS003G021082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G021082F04U = N3.frac (34961367813003369024421) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34961367813003369024421 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (34961367813003369024421 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082F04U / q11EdgeS003G021082Y) = N3.frac (34961367813003369024421) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082F04AtanArgument = N3.frac (34961367813003369024421) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34961367813003369024421 : Int) * 1608794535850000000000 = (34961367813003369024421 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082F04U / q11EdgeS003G021082Y) = q11EdgeS003G021082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082F04LogK : Int := 6
def q11EdgeS003G021082F04LogDown : Rat := ((809458795069 : Rat) / 1099511627776)
def q11EdgeS003G021082F04LogUp : Rat := ((404729397535 : Rat) / 549755813888)
def q11EdgeS003G021082F04LogY : Rat := ((-290052832707 : Rat) / 1908970422845)
theorem q11EdgeS003G021082F04LogK_exact : logRed q11EdgeS003G021082F04LogArgument = q11EdgeS003G021082F04LogK := by
  have hBridge1 : q11EdgeS003G021082F04LogArgument = N3.frac (1224885459214688791308129632072871549294385241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8442436444745480156033924869375802445008361 : Int) * 1224885459214688791308129632072871549294385241 + (-397779771127858117890323832635921650875312824 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082F04LogArgument.num = (1224885459214688791308129632072871549294385241 : Int) ∧ q11EdgeS003G021082F04LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (8442436444745480156033924869375802445008361) (-397779771127858117890323832635921650875312824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1224885459214688791308129632072871549294385241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1224885459214688791308129632072871549294385241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1224885459214688791308129632072871549294385241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (831898926358544048245638819186244992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1224885459214688791308129632072871549294385241 : Int) * 1 * (831898926358544048245638819186244992800000000 : Int) = (1224885459214688791308129632072871549294385241 : Int) * 25996841448704501507676213099570156025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082F04LogArgument / pow2z (5 : Int)) = N3.frac (1224885459214688791308129632072871549294385241) (831898926358544048245638819186244992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (831898926358544048245638819186244992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831898926358544048245638819186244992799999999 rfl
  have hInt41 : (4 : Int) * 831898926358544048245638819186244992800000000 < (1224885459214688791308129632072871549294385241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347060672209890180941833619473634676683155722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G021082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G021082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1224885459214688791308129632072871549294385241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G021082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G021082F04LogDown_exact : rdn (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK) = q11EdgeS003G021082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogArgument = N3.frac (1224885459214688791308129632072871549294385241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1663797852717088096491277638372489985600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224885459214688791308129632072871549294385241 : Int) * 1 * (1663797852717088096491277638372489985600000000 : Int) = (1224885459214688791308129632072871549294385241 : Int) * 25996841448704501507676213099570156025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK) = N3.frac (1224885459214688791308129632072871549294385241) (1663797852717088096491277638372489985600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1663797852717088096491277638372489985600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (809458795069 : Int) * 1663797852717088096491277638372489985600000000 ≤ (1224885459214688791308129632072871549294385241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532073248311168317123312274183379542740054016 rfl
  have hInt18 : (1224885459214688791308129632072871549294385241 : Int) * 1099511627776 < ((809458795069 : Int)+1) * 1663797852717088096491277638372489985600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131724604405919779367965364189110442859945983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK)) = N3.frac (809458795069) 1099511627776 := root129_rdn_cert (809458795069 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F04LogDown = N3.frac (809458795069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809458795069 : Int) * 1099511627776 = (809458795069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK)) = q11EdgeS003G021082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F04LogUp_exact : rup (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK) = q11EdgeS003G021082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogArgument = N3.frac (1224885459214688791308129632072871549294385241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1663797852717088096491277638372489985600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224885459214688791308129632072871549294385241 : Int) * 1 * (1663797852717088096491277638372489985600000000 : Int) = (1224885459214688791308129632072871549294385241 : Int) * 25996841448704501507676213099570156025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK) = N3.frac (1224885459214688791308129632072871549294385241) (1663797852717088096491277638372489985600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1663797852717088096491277638372489985600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((809458795070 : Int)-1) * 1663797852717088096491277638372489985600000000 < (1224885459214688791308129632072871549294385241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532073248311168317123312274183379542740054015 rfl
  have hInt18 : (1224885459214688791308129632072871549294385241 : Int) * 1099511627776 ≤ (809458795070 : Int) * 1663797852717088096491277638372489985600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131724604405919779367965364189110442859945984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK)) = N3.frac (809458795070) 1099511627776 := root129_rup_cert (809458795070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082F04LogUp = N3.frac (404729397535) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809458795070 : Int) * 549755813888 = (404729397535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082F04LogArgument / pow2z q11EdgeS003G021082F04LogK)) = q11EdgeS003G021082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082F04LogY_exact : logCoordinate q11EdgeS003G021082F04LogDown = q11EdgeS003G021082F04LogY := by
  have hBridge1 : q11EdgeS003G021082F04LogDown = N3.frac (809458795069) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((809458795069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-290052832707 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082F04LogDown - (1 : Rat)) = N3.frac (-290052832707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((809458795069 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1908970422845 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082F04LogDown + (1 : Rat)) = N3.frac (1908970422845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-290052832707 : Int) * 1099511627776 * (1908970422845 : Int) = (-290052832707 : Int) * 1099511627776 * (1908970422845 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082F04LogDown - (1 : Rat)) / (q11EdgeS003G021082F04LogDown + (1 : Rat))) = N3.frac (-290052832707) (1908970422845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082F04LogDown = ((q11EdgeS003G021082F04LogDown - (1 : Rat)) / (q11EdgeS003G021082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082F04LogDown = N3.frac (-290052832707) (1908970422845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt23 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-290052832707 : Int) * 1908970422845 = (-290052832707 : Int) * 1908970422845 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082F04LogDown = q11EdgeS003G021082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082F04LogH0 : Rat := ((4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188 : Rat) / 4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375)
def q11EdgeS003G021082F04LogH1 : Rat := ((1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911 : Rat) / 3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125)
def q11EdgeS003G021082F04LogH2 : Rat := ((68889865767197853430911310343981825482281339669634478294656417897476560288 : Rat) / 338760868427224810777089565368500860108794743367760131527220511921758859375)
def q11EdgeS003G021082F04LogH3 : Rat := ((13522921064698228203441292842458151745087934982037 : Rat) / 92959726727097813556214367188862342326980914904375)
def q11EdgeS003G021082F04LogH4 : Rat := ((3713002240010853948851356 : Rat) / 32797512677673162881046225)
def q11EdgeS003G021082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F04LogP1 : Rat := ((84130645761354928947849 : Rat) / 3644168075297018097894025)
def q11EdgeS003G021082F04LogP2 : Rat := ((7077965556222588072284743298394199198161726801 : Rat) / 13279960961013973365173481026980334618140130700625)
def q11EdgeS003G021082F04LogP3 : Rat := ((595473812921634061243793145601364853974248586855639201709419914601049 : Rat) / 48394409775317830111012795052642980015542106195394304503888644560251265625)
def q11EdgeS003G021082F04LogP4 : Rat := ((50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601 : Rat) / 176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625)
def q11EdgeS003G021082F04LogP5 : Rat := ((4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249 : Rat) / 642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625)
def q11EdgeS003G021082F04LogP6 : Rat := ((354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401 : Rat) / 2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625)
theorem q11EdgeS003G021082F04LogH6_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 6 0 = q11EdgeS003G021082F04LogH6 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082F04LogH5_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 5 1 = q11EdgeS003G021082F04LogH5 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84130645761354928947849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3644168075297018097894025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH6)) = q11EdgeS003G021082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 5 0 q11EdgeS003G021082F04LogH6 q11EdgeS003G021082F04LogH5 q11EdgeS003G021082F04LogH6_exact hBridge32
theorem q11EdgeS003G021082F04LogH4_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 4 2 = q11EdgeS003G021082F04LogH4 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH4 = N3.frac (3713002240010853948851356) (32797512677673162881046225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84130645761354928947849 : Int) * (1 : Int) * (3644168075297018097894025 : Int) = (7648240523759538995259 : Int) * 3644168075297018097894025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH5) = N3.frac (7648240523759538995259) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32797512677673162881046225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3644168075297018097894025 + (7648240523759538995259 : Int) * 9) * (32797512677673162881046225 : Int) = (3713002240010853948851356 : Int) * 9 * 3644168075297018097894025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH5)) = N3.frac (3713002240010853948851356) (32797512677673162881046225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32797512677673162881046225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32797512677673162881046225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3713002240010853948851356 : Int) * 32797512677673162881046225 = (3713002240010853948851356 : Int) * 32797512677673162881046225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH5)) = q11EdgeS003G021082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 4 1 q11EdgeS003G021082F04LogH5 q11EdgeS003G021082F04LogH4 q11EdgeS003G021082F04LogH5_exact hBridge32
theorem q11EdgeS003G021082F04LogH3_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 3 3 = q11EdgeS003G021082F04LogH3 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH3 = N3.frac (13522921064698228203441292842458151745087934982037) (92959726727097813556214367188862342326980914904375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F04LogH4 = N3.frac (3713002240010853948851356) (32797512677673162881046225) := rfl
  have hInt19 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32797512677673162881046225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13279960961013973365173481026980334618140130700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84130645761354928947849 : Int) * (3713002240010853948851356 : Int) * (13279960961013973365173481026980334618140130700625 : Int) = (34708586240607834038258830782545303849686325916 : Int) * 3644168075297018097894025 * 32797512677673162881046225 := rfl
  have hBridge23 : ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH4) = N3.frac (34708586240607834038258830782545303849686325916) (13279960961013973365173481026980334618140130700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13279960961013973365173481026980334618140130700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92959726727097813556214367188862342326980914904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13279960961013973365173481026980334618140130700625 + (34708586240607834038258830782545303849686325916 : Int) * 7) * (92959726727097813556214367188862342326980914904375 : Int) = (13522921064698228203441292842458151745087934982037 : Int) * 7 * 13279960961013973365173481026980334618140130700625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH4)) = N3.frac (13522921064698228203441292842458151745087934982037) (92959726727097813556214367188862342326980914904375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92959726727097813556214367188862342326980914904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92959726727097813556214367188862342326980914904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13522921064698228203441292842458151745087934982037 : Int) * 92959726727097813556214367188862342326980914904375 = (13522921064698228203441292842458151745087934982037 : Int) * 92959726727097813556214367188862342326980914904375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH4)) = q11EdgeS003G021082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 3 2 q11EdgeS003G021082F04LogH4 q11EdgeS003G021082F04LogH3 q11EdgeS003G021082F04LogH4_exact hBridge32
theorem q11EdgeS003G021082F04LogH2_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 2 4 = q11EdgeS003G021082F04LogH2 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH2 = N3.frac (68889865767197853430911310343981825482281339669634478294656417897476560288) (338760868427224810777089565368500860108794743367760131527220511921758859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F04LogH3 = N3.frac (13522921064698228203441292842458151745087934982037) (92959726727097813556214367188862342326980914904375) := rfl
  have hInt19 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92959726727097813556214367188862342326980914904375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84130645761354928947849 : Int) * (13522921064698228203441292842458151745087934982037 : Int) * (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) = (1137692081752891275493397270281653460522390996082451989212315513124788413 : Int) * 3644168075297018097894025 * 92959726727097813556214367188862342326980914904375 := rfl
  have hBridge23 : ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH3) = N3.frac (1137692081752891275493397270281653460522390996082451989212315513124788413) (338760868427224810777089565368500860108794743367760131527220511921758859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338760868427224810777089565368500860108794743367760131527220511921758859375 + (1137692081752891275493397270281653460522390996082451989212315513124788413 : Int) * 5) * (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) = (68889865767197853430911310343981825482281339669634478294656417897476560288 : Int) * 5 * 338760868427224810777089565368500860108794743367760131527220511921758859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH3)) = N3.frac (68889865767197853430911310343981825482281339669634478294656417897476560288) (338760868427224810777089565368500860108794743367760131527220511921758859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68889865767197853430911310343981825482281339669634478294656417897476560288 : Int) * 338760868427224810777089565368500860108794743367760131527220511921758859375 = (68889865767197853430911310343981825482281339669634478294656417897476560288 : Int) * 338760868427224810777089565368500860108794743367760131527220511921758859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH3)) = q11EdgeS003G021082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 2 3 q11EdgeS003G021082F04LogH3 q11EdgeS003G021082F04LogH2 q11EdgeS003G021082F04LogH3_exact hBridge32
theorem q11EdgeS003G021082F04LogH1_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 1 5 = q11EdgeS003G021082F04LogH1 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH1 = N3.frac (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911) (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F04LogH2 = N3.frac (68889865767197853430911310343981825482281339669634478294656417897476560288) (338760868427224810777089565368500860108794743367760131527220511921758859375) := rfl
  have hInt19 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338760868427224810777089565368500860108794743367760131527220511921758859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1234501541882386225062968117215362340377807558399560864666758688888477024921779400600303573627734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84130645761354928947849 : Int) * (68889865767197853430911310343981825482281339669634478294656417897476560288 : Int) * (1234501541882386225062968117215362340377807558399560864666758688888477024921779400600303573627734375 : Int) = (5795748893407414108169808315253114684065557749474139514640932023973317339593794747463159456420512 : Int) * 3644168075297018097894025 * 338760868427224810777089565368500860108794743367760131527220511921758859375 := rfl
  have hBridge23 : ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH2) = N3.frac (5795748893407414108169808315253114684065557749474139514640932023973317339593794747463159456420512) (1234501541882386225062968117215362340377807558399560864666758688888477024921779400600303573627734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1234501541882386225062968117215362340377807558399560864666758688888477024921779400600303573627734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1234501541882386225062968117215362340377807558399560864666758688888477024921779400600303573627734375 + (5795748893407414108169808315253114684065557749474139514640932023973317339593794747463159456420512 : Int) * 3) * (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 : Int) = (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911 : Int) * 3 * 1234501541882386225062968117215362340377807558399560864666758688888477024921779400600303573627734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH2)) = N3.frac (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911) (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911 : Int) * 3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 = (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911 : Int) * 3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH2)) = q11EdgeS003G021082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 1 4 q11EdgeS003G021082F04LogH2 q11EdgeS003G021082F04LogH1 q11EdgeS003G021082F04LogH2_exact hBridge32
theorem q11EdgeS003G021082F04LogH0_exact : hsum (q11EdgeS003G021082F04LogY ^ 2) 0 6 = q11EdgeS003G021082F04LogH0 := by
  have hBridge1 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt2 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge6 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge8 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082F04LogH0 = N3.frac (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188) (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082F04LogH1 = N3.frac (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911) (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125) := rfl
  have hInt19 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (84130645761354928947849 : Int) * (1251888788562608467387477542161121684430004231647983283210681484960396976940560784842693051996995911 : Int) * (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) = (35107404067724190970154493358431015551011226223198622285691006372219104982325621186249206940397154445475813225999995081813 : Int) * 3644168075297018097894025 * 3703504625647158675188904351646087021133422675198682594000276066665431074765338201800910720883203125 := rfl
  have hBridge23 : ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH1) = N3.frac (35107404067724190970154493358431015551011226223198622285691006372219104982325621186249206940397154445475813225999995081813) (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 + (35107404067724190970154493358431015551011226223198622285691006372219104982325621186249206940397154445475813225999995081813 : Int) * 1) * (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) = (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188 : Int) * 1 * 4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH1)) = N3.frac (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188) (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188 : Int) * 4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 = (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188 : Int) * 4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082F04LogY ^ 2) * q11EdgeS003G021082F04LogH1)) = q11EdgeS003G021082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 0 5 q11EdgeS003G021082F04LogH1 q11EdgeS003G021082F04LogH0 q11EdgeS003G021082F04LogH1_exact hBridge32
theorem q11EdgeS003G021082F04LogP0_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F04LogP0 := by
  have hBridge1 : q11EdgeS003G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082F04LogP1_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F04LogP1 := by
  have hBridge1 : q11EdgeS003G021082F04LogP1 = N3.frac (84130645761354928947849) (3644168075297018097894025) := rfl
  have hBridge2 : q11EdgeS003G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt4 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge8 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge10 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (84130645761354928947849 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1 * 3644168075297018097894025 := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogP0 * (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84130645761354928947849 : Int) * 3644168075297018097894025 = (84130645761354928947849 : Int) * 3644168075297018097894025 := rfl
  have hBridge19 : (q11EdgeS003G021082F04LogP0 * (q11EdgeS003G021082F04LogY ^ 2)) = q11EdgeS003G021082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 0 q11EdgeS003G021082F04LogP0 q11EdgeS003G021082F04LogP1 q11EdgeS003G021082F04LogP0_exact hBridge19
theorem q11EdgeS003G021082F04LogP2_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F04LogP2 := by
  have hBridge1 : q11EdgeS003G021082F04LogP2 = N3.frac (7077965556222588072284743298394199198161726801) (13279960961013973365173481026980334618140130700625) := rfl
  have hBridge2 : q11EdgeS003G021082F04LogP1 = N3.frac (84130645761354928947849) (3644168075297018097894025) := rfl
  have hBridge3 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt4 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge8 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge10 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge9.trans hBridge8
  have hInt11 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13279960961013973365173481026980334618140130700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84130645761354928947849 : Int) * (84130645761354928947849 : Int) * (13279960961013973365173481026980334618140130700625 : Int) = (7077965556222588072284743298394199198161726801 : Int) * 3644168075297018097894025 * 3644168075297018097894025 := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogP1 * (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (7077965556222588072284743298394199198161726801) (13279960961013973365173481026980334618140130700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13279960961013973365173481026980334618140130700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13279960961013973365173481026980334618140130700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7077965556222588072284743298394199198161726801 : Int) * 13279960961013973365173481026980334618140130700625 = (7077965556222588072284743298394199198161726801 : Int) * 13279960961013973365173481026980334618140130700625 := rfl
  have hBridge19 : (q11EdgeS003G021082F04LogP1 * (q11EdgeS003G021082F04LogY ^ 2)) = q11EdgeS003G021082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 1 q11EdgeS003G021082F04LogP1 q11EdgeS003G021082F04LogP2 q11EdgeS003G021082F04LogP1_exact hBridge19
theorem q11EdgeS003G021082F04LogP3_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F04LogP3 := by
  have hBridge1 : q11EdgeS003G021082F04LogP3 = N3.frac (595473812921634061243793145601364853974248586855639201709419914601049) (48394409775317830111012795052642980015542106195394304503888644560251265625) := rfl
  have hBridge2 : q11EdgeS003G021082F04LogP2 = N3.frac (7077965556222588072284743298394199198161726801) (13279960961013973365173481026980334618140130700625) := rfl
  have hBridge3 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt4 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge8 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge10 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge9.trans hBridge8
  have hInt11 : (13279960961013973365173481026980334618140130700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48394409775317830111012795052642980015542106195394304503888644560251265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7077965556222588072284743298394199198161726801 : Int) * (84130645761354928947849 : Int) * (48394409775317830111012795052642980015542106195394304503888644560251265625 : Int) = (595473812921634061243793145601364853974248586855639201709419914601049 : Int) * 13279960961013973365173481026980334618140130700625 * 3644168075297018097894025 := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogP2 * (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (595473812921634061243793145601364853974248586855639201709419914601049) (48394409775317830111012795052642980015542106195394304503888644560251265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48394409775317830111012795052642980015542106195394304503888644560251265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48394409775317830111012795052642980015542106195394304503888644560251265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (595473812921634061243793145601364853974248586855639201709419914601049 : Int) * 48394409775317830111012795052642980015542106195394304503888644560251265625 = (595473812921634061243793145601364853974248586855639201709419914601049 : Int) * 48394409775317830111012795052642980015542106195394304503888644560251265625 := rfl
  have hBridge19 : (q11EdgeS003G021082F04LogP2 * (q11EdgeS003G021082F04LogY ^ 2)) = q11EdgeS003G021082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 2 q11EdgeS003G021082F04LogP2 q11EdgeS003G021082F04LogP3 q11EdgeS003G021082F04LogP2_exact hBridge19
theorem q11EdgeS003G021082F04LogP4_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F04LogP4 := by
  have hBridge1 : q11EdgeS003G021082F04LogP4 = N3.frac (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601) (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625) := rfl
  have hBridge2 : q11EdgeS003G021082F04LogP3 = N3.frac (595473812921634061243793145601364853974248586855639201709419914601049) (48394409775317830111012795052642980015542106195394304503888644560251265625) := rfl
  have hBridge3 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt4 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge8 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge10 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge9.trans hBridge8
  have hInt11 : (48394409775317830111012795052642980015542106195394304503888644560251265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595473812921634061243793145601364853974248586855639201709419914601049 : Int) * (84130645761354928947849 : Int) * (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 : Int) = (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601 : Int) * 48394409775317830111012795052642980015542106195394304503888644560251265625 * 3644168075297018097894025 := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogP3 * (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601) (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601 : Int) * 176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 = (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601 : Int) * 176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 := rfl
  have hBridge19 : (q11EdgeS003G021082F04LogP3 * (q11EdgeS003G021082F04LogY ^ 2)) = q11EdgeS003G021082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 3 q11EdgeS003G021082F04LogP3 q11EdgeS003G021082F04LogP4 q11EdgeS003G021082F04LogP3_exact hBridge19
theorem q11EdgeS003G021082F04LogP5_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F04LogP5 := by
  have hBridge1 : q11EdgeS003G021082F04LogP5 = N3.frac (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249) (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625) := rfl
  have hBridge2 : q11EdgeS003G021082F04LogP4 = N3.frac (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601) (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625) := rfl
  have hBridge3 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt4 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge8 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge10 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge9.trans hBridge8
  have hInt11 : (176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50097596415073330553665248030595382177273091366906070101313079605214807750524766754161693601 : Int) * (84130645761354928947849 : Int) * (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 : Int) = (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249 : Int) * 176357363126055175008995445316480334339686794057080123523822669841211003560254200085757653375390625 * 3644168075297018097894025 := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogP4 * (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249) (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249 : Int) * 642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 = (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249 : Int) * 642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 := rfl
  have hBridge19 : (q11EdgeS003G021082F04LogP4 * (q11EdgeS003G021082F04LogY ^ 2)) = q11EdgeS003G021082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 4 q11EdgeS003G021082F04LogP4 q11EdgeS003G021082F04LogP5 q11EdgeS003G021082F04LogP4_exact hBridge19
theorem q11EdgeS003G021082F04LogP6_exact : (q11EdgeS003G021082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F04LogP6 := by
  have hBridge1 : q11EdgeS003G021082F04LogP6 = N3.frac (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401) (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625) := rfl
  have hBridge2 : q11EdgeS003G021082F04LogP5 = N3.frac (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249) (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625) := rfl
  have hBridge3 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hInt4 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge8 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge10 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge9.trans hBridge8
  have hInt11 : (642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4214743137491858980834234793735815578992630193103779447372999697901791207348737285660055782803222220112822846014249 : Int) * (84130645761354928947849 : Int) * (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 : Int) = (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401 : Int) * 642675872547533798001625810409671168652998525044474967917474409119058259508071041694895897421199742519710511128074228515625 * 3644168075297018097894025 := rfl
  have hBridge15 : (q11EdgeS003G021082F04LogP5 * (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401) (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401 : Int) * 2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 = (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401 : Int) * 2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 := rfl
  have hBridge19 : (q11EdgeS003G021082F04LogP5 * (q11EdgeS003G021082F04LogY ^ 2)) = q11EdgeS003G021082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04LogY ^ 2) 5 q11EdgeS003G021082F04LogP5 q11EdgeS003G021082F04LogP6 q11EdgeS003G021082F04LogP5_exact hBridge19
def q11EdgeS003G021082F04LogPositive : QI := ⟨((4236008808485 : Rat) / 1099511627776), ((4236008808591 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082F04LogPositive_exact : logPos q11EdgeS003G021082F04LogArgument q11EdgeS003G021082F04LogK = q11EdgeS003G021082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082F04LogArgument q11EdgeS003G021082F04LogK q11EdgeS003G021082F04LogDown q11EdgeS003G021082F04LogUp q11EdgeS003G021082F04LogY q11EdgeS003G021082F04LogH0 q11EdgeS003G021082F04LogP6 q11EdgeS003G021082F04LogPositive
    q11EdgeS003G021082F04LogDown_exact q11EdgeS003G021082F04LogUp_exact q11EdgeS003G021082F04LogY_exact q11EdgeS003G021082F04LogH0_exact q11EdgeS003G021082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04LogDown = N3.frac (809458795069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082F04LogUp = N3.frac (404729397535) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082F04LogY = N3.frac (-290052832707) (1908970422845) := rfl
  have hBridge7 : q11EdgeS003G021082F04LogH0 = N3.frac (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188) (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375) := rfl
  have hBridge8 : q11EdgeS003G021082F04LogP6 = N3.frac (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401) (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (809458795069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809458795068 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1908970422845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908970422844 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-290052832707 : Int) * 1 < (0 : Int) * 1908970422845 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290052832706 rfl
  have hBridge16 : q11EdgeS003G021082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082F04LogY) = N3.frac (290052832707) (1908970422845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-290052832707) (1908970422845))
  have hInt18 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-290052832707 : Int) * (4533838511900460776981535166226129196122000901534523397708011870205626921538822913050520488888795352083449391122519594691188 : Int) * (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) = (-1315052703412818178382040455997424888254943120654896294660379194222322903163155617404741026402937610584619910146761186939292598291085916 : Int) * 1908970422845 * 4498731107832736586011380672867698180570989675311324775422320863833407816556497291864271281948398197637973577896519599609375 := rfl
  have hBridge22 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0) = N3.frac (-1315052703412818178382040455997424888254943120654896294660379194222322903163155617404741026402937610584619910146761186939292598291085916) (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1315052703412818178382040455997424888254943120654896294660379194222322903163155617404741026402937610584619910146761186939292598291085916 : Int) * (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) = (-2630105406825636356764080911994849776509886241309792589320758388444645806326311234809482052805875221169239820293522373878585196582171832 : Int) * 1 * 8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) = N3.frac (-2630105406825636356764080911994849776509886241309792589320758388444645806326311234809482052805875221169239820293522373878585196582171832) (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4470844805074186182784793033483476473925464273507004243109513620206429250732007557579054413243872342902479370400338284037671622141166450315263431671397705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290052832707 : Int) * (354589061875429240285175274346159378706273764565206850778973653755057060482668394176675584852135483924152864042164215476257656140831900401 : Int) * (4470844805074186182784793033483476473925464273507004243109513620206429250732007557579054413243872342902479370400338284037671622141166450315263431671397705078125 : Int) = (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * 1908970422845 * 2342018897501377951887474904070860548925564814049749575029023278029032018599539884260418997232539777004980362566942840599237384011605634414306640625 := rfl
  have hBridge32 : ((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) = N3.frac (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507) (4470844805074186182784793033483476473925464273507004243109513620206429250732007557579054413243872342902479370400338284037671622141166450315263431671397705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1908970422845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-290052832707 : Int) * (-290052832707 : Int) * (3644168075297018097894025 : Int) = (84130645761354928947849 : Int) * 1908970422845 * 1908970422845 := rfl
  have hBridge37 : (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) = N3.frac (84130645761354928947849) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082F04LogY ^ 2) = (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogY) := pow_two q11EdgeS003G021082F04LogY
  have hBridge39 : (q11EdgeS003G021082F04LogY ^ 2) = N3.frac (84130645761354928947849) (3644168075297018097894025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3644168075297018097894025 - (84130645761354928947849 : Int) * 1) * (3644168075297018097894025 : Int) = (3560037429535663168946176 : Int) * 1 * 3644168075297018097894025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2)) = N3.frac (3560037429535663168946176) (3644168075297018097894025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4470844805074186182784793033483476473925464273507004243109513620206429250732007557579054413243872342902479370400338284037671622141166450315263431671397705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3644168075297018097894025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4367629186919956735303898744165200981429914662466202035591120799191809800861411190888733955483589183175077211923068588749320303531990920008190184652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3560037429535663168946176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * 3644168075297018097894025 * (4367629186919956735303898744165200981429914662466202035591120799191809800861411190888733955483589183175077211923068588749320303531990920008190184652800000000000 : Int) = (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * 4470844805074186182784793033483476473925464273507004243109513620206429250732007557579054413243872342902479370400338284037671622141166450315263431671397705078125 * (3560037429535663168946176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))) = N3.frac (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507) (4367629186919956735303898744165200981429914662466202035591120799191809800861411190888733955483589183175077211923068588749320303531990920008190184652800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4367629186919956735303898744165200981429914662466202035591120799191809800861411190888733955483589183175077211923068588749320303531990920008190184652800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * (2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 : Int) = (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * 1 * 4367629186919956735303898744165200981429914662466202035591120799191809800861411190888733955483589183175077211923068588749320303531990920008190184652800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2)))) = N3.frac (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507) (2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G021082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G021082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((404729397535 : Int) * 1099511627776 - (809458795069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G021082F04LogUp - q11EdgeS003G021082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809458795069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (809458795069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (809458795069 : Int) = (1 : Int) * 1099511627776 * (809458795069 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082F04LogUp - q11EdgeS003G021082F04LogDown) / q11EdgeS003G021082F04LogDown) = N3.frac (1) (809458795069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3057340430843969714712729120915640687000940263726341424913784559434266860602987833622113768838512428222554048346148012124524212472393644005733129256960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2630105406825636356764080911994849776509886241309792589320758388444645806326311234809482052805875221169239820293522373878585196582171832 : Int) * 2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 - (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * 8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875) * (3057340430843969714712729120915640687000940263726341424913784559434266860602987833622113768838512428222554048346148012124524212472393644005733129256960000000000 : Int) = (-936327369336328196952042046486252805854197299066990258423421030355049029424040994849649165005848378002177152040695205652193556407517788715417814095429874033153 : Int) * 8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 * 2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) = N3.frac (-936327369336328196952042046486252805854197299066990258423421030355049029424040994849649165005848378002177152040695205652193556407517788715417814095429874033153) (3057340430843969714712729120915640687000940263726341424913784559434266860602987833622113768838512428222554048346148012124524212472393644005733129256960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3057340430843969714712729120915640687000940263726341424913784559434266860602987833622113768838512428222554048346148012124524212472393644005733129256960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-936327369336328196952042046486252805854197299066990258423421030355049029424040994849649165005848378002177152040695205652193556407517788715417814095429874033153 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 3057340430843969714712729120915640687000940263726341424913784559434266860602987833622113768838512428222554048346148012124524212472393644005733129256960000000000) * (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 : Int) = (575136427176378328654850509239914907419496000627951392500326514461024433370499472961159681650634681297727464842483883046057812427203230984382098513050798266891783935779 : Int) * 3057340430843969714712729120915640687000940263726341424913784559434266860602987833622113768838512428222554048346148012124524212472393644005733129256960000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogK : Rat) * L2.lo)) = N3.frac (575136427176378328654850509239914907419496000627951392500326514461024433370499472961159681650634681297727464842483883046057812427203230984382098513050798266891783935779) (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2630105406825636356764080911994849776509886241309792589320758388444645806326311234809482052805875221169239820293522373878585196582171832 : Int) * 2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 + (102849561843885949106252048822099395079849882324775047281843957825776107919418596409083616414527836850350798550716772985756862267044646438820139215507 : Int) * 8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875) * (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 : Int) = (-4681636845241747118945806944943735345761594964217052939570254489829429737559339463376385475302071260207496044298564848550932960236992871838464020333667421148667 : Int) * 8587944625185414452131647075066510414506439324019188913555072522883326187209184827082235327448823922815398301226056565720138690576171875 * 2183814593459978367651949372082600490714957331233101017795560399595904900430705595444366977741794591587538605961534294374660151765995460004095092326400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) = N3.frac (-4681636845241747118945806944943735345761594964217052939570254489829429737559339463376385475302071260207496044298564848550932960236992871838464020333667421148667) (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809458795069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4681636845241747118945806944943735345761594964217052939570254489829429737559339463376385475302071260207496044298564848550932960236992871838464020333667421148667 : Int) * 809458795069 + (1 : Int) * 15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000) * (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 : Int) = (-4681636845222862028997631414443582420744494307958416876400682258835425356078025109406330398262384800900504146769141711809055266974752067811784252474467421148667 : Int) * 15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 * 809458795069 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogUp - q11EdgeS003G021082F04LogDown) / q11EdgeS003G021082F04LogDown)) = N3.frac (-4681636845222862028997631414443582420744494307958416876400682258835425356078025109406330398262384800900504146769141711809055266974752067811784252474467421148667) (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4681636845222862028997631414443582420744494307958416876400682258835425356078025109406330398262384800900504146769141711809055266974752067811784252474467421148667 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000) * (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 : Int) = (575136427190624216895615148213674679880119770754943615511327013492778437606725971023903269859472051650452513929392962043114346963465157899704760079231010750654186219741 : Int) * 15286702154219848573563645604578203435004701318631707124568922797171334303014939168110568844192562141112770241730740060622621062361968220028665646284800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogUp - q11EdgeS003G021082F04LogDown) / q11EdgeS003G021082F04LogDown)) + ((q11EdgeS003G021082F04LogK : Rat) * L2.hi)) = N3.frac (575136427190624216895615148213674679880119770754943615511327013492778437606725971023903269859472051650452513929392962043114346963465157899704760079231010750654186219741) (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4236008808485 : Int) * 149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 ≤ (575136427176378328654850509239914907419496000627951392500326514461024433370499472961159681650634681297727464842483883046057812427203230984382098513050798266891783935779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63406013298100316519386008028631731179444872018320783313679319956706872827047599244863703018989586594960722218522474628231398282367890895833759486385043268856136597504 rfl
  have hInt115 : (575136427176378328654850509239914907419496000627951392500326514461024433370499472961159681650634681297727464842483883046057812427203230984382098513050798266891783935779 : Int) * 1099511627776 < ((4236008808485 : Int)+1) * 149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85878187426702892206821468578577286740522914296441981574689066734419438725832666068716070850078403064343674673379283776286385529760705002883678465614956731143863402495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogK : Rat) * L2.lo))) = N3.frac (4236008808485) 1099511627776 := root129_rdn_cert (4236008808485 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4236008808591 : Int)-1) * 149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 < (575136427190624216895615148213674679880119770754943615511327013492778437606725971023903269859472051650452513929392962043114346963465157899704760079231010750654186219741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52084705911868597207178533239503206230088666686193114787155827567840672565932993324804751750932671284902989135441642816776658969631456422061753109539947336054935126015 rfl
  have hInt119 : (575136427190624216895615148213674679880119770754943615511327013492778437606725971023903269859472051650452513929392962043114346963465157899704760079231010750654186219741 : Int) * 1099511627776 ≤ (4236008808591 : Int) * 149284200724803208726207476607209017919967786314762764888368386691126311552880265313579773869067989659304396891901758404517783812128595898717437952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97199494812934611519028943367705811689879119628569650101212559123285638986947271988775022118135318374401407756460115587741124842497139476655684842460052663945064873984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogUp - q11EdgeS003G021082F04LogDown) / q11EdgeS003G021082F04LogDown)) + ((q11EdgeS003G021082F04LogK : Rat) * L2.hi))) = N3.frac (4236008808591) 1099511627776 := root129_rup_cert (4236008808591 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082F04LogPositive.lo = N3.frac (4236008808485) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G021082F04LogPositive.hi = N3.frac (4236008808591) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4236008808485 : Int) * 1099511627776 = (4236008808485 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogK : Rat) * L2.lo))) = q11EdgeS003G021082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4236008808591 : Int) * 1099511627776 = (4236008808591 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082F04LogY * q11EdgeS003G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082F04LogY) * q11EdgeS003G021082F04LogP6) / ((1 : Rat) - (q11EdgeS003G021082F04LogY ^ 2))))) + ((q11EdgeS003G021082F04LogUp - q11EdgeS003G021082F04LogDown) / q11EdgeS003G021082F04LogDown)) + ((q11EdgeS003G021082F04LogK : Rat) * L2.hi))) = q11EdgeS003G021082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082F04LogValue : QI := ⟨((4236008808485 : Rat) / 1099511627776), ((4236008808591 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082F04LogValue_exact : logI q11EdgeS003G021082F04LogArgument = q11EdgeS003G021082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082F04LogArgument q11EdgeS003G021082F04LogK q11EdgeS003G021082F04LogPositive q11EdgeS003G021082F04LogValue q11EdgeS003G021082F04LogK_exact q11EdgeS003G021082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04LogArgument = N3.frac (1224885459214688791308129632072871549294385241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (1224885459214688791308129632072871549294385241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224885459214688791308129632072871549294385240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F04LogPositive.lo = N3.frac (4236008808485) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082F04LogPositive.hi = N3.frac (4236008808591) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082F04LogValue.lo = N3.frac (4236008808485) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082F04LogValue.hi = N3.frac (4236008808591) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4236008808485 : Int) * 1099511627776 = (4236008808485 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082F04LogPositive.lo = q11EdgeS003G021082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4236008808591 : Int) * 1099511627776 = (4236008808591 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082F04LogPositive.hi = q11EdgeS003G021082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082F04AtanMagnitude : Rat := ((34961367813003369024421 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082F04AtanReduced : Rat := ((1608794535850000000000 : Rat) / 34961367813003369024421)
def q11EdgeS003G021082F04AtanRatio : Rat := ((1608794535850000000000 : Rat) / 34961367813003369024421)
def q11EdgeS003G021082F04AtanDown : Rat := ((6324438979 : Rat) / 137438953472)
def q11EdgeS003G021082F04AtanUp : Rat := ((50595511833 : Rat) / 1099511627776)
def q11EdgeS003G021082F04AtanIndex : Nat := 0
theorem q11EdgeS003G021082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082F04AtanArgument = q11EdgeS003G021082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082F04AtanArgument = N3.frac (34961367813003369024421) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (34961367813003369024421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34961367813003369024421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082F04AtanMagnitude = N3.frac (34961367813003369024421) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34961367813003369024421 : Int) * 1608794535850000000000 = (34961367813003369024421 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082F04AtanArgument = q11EdgeS003G021082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082F04AtanMagnitude = q11EdgeS003G021082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G021082F04AtanMagnitude = N3.frac (34961367813003369024421) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (34961367813003369024421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33352573277153369024420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (34961367813003369024421 : Int) = (1608794535850000000000 : Int) * 1 * (34961367813003369024421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082F04AtanMagnitude) = N3.frac (1608794535850000000000) (34961367813003369024421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082F04AtanReduced = N3.frac (1608794535850000000000) (34961367813003369024421) := rfl
  have hInt14 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 34961367813003369024421 = (1608794535850000000000 : Int) * 34961367813003369024421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082F04AtanMagnitude) = q11EdgeS003G021082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082F04AtanIndex_exact : atIdx q11EdgeS003G021082F04AtanReduced = q11EdgeS003G021082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G021082F04AtanReduced = N3.frac (1608794535850000000000) (34961367813003369024421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34961367813003369024421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34961367813003369024420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1608794535850000000000 : Int) * 8 < (1 : Int) * 34961367813003369024421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22091011526203369024420 rfl
  have hBridge13 : q11EdgeS003G021082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G021082F04AtanIndex]
theorem q11EdgeS003G021082F04AtanRatio_exact : (q11EdgeS003G021082F04AtanReduced - (q11EdgeS003G021082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082F04AtanReduced * ((q11EdgeS003G021082F04AtanIndex : Rat) / 4)) = q11EdgeS003G021082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G021082F04AtanReduced = N3.frac (1608794535850000000000) (34961367813003369024421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G021082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G021082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G021082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 1 - (0 : Int) * 34961367813003369024421) * (34961367813003369024421 : Int) = (1608794535850000000000 : Int) * 34961367813003369024421 * 1 := rfl
  have hBridge16 : (q11EdgeS003G021082F04AtanReduced - ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1608794535850000000000) (34961367813003369024421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34961367813003369024421 * 1 := rfl
  have hBridge22 : (q11EdgeS003G021082F04AtanReduced * ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082F04AtanReduced * ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1608794535850000000000 : Int) * 1 * (34961367813003369024421 : Int) = (1608794535850000000000 : Int) * 34961367813003369024421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F04AtanReduced - ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F04AtanReduced * ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1608794535850000000000) (34961367813003369024421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082F04AtanRatio = N3.frac (1608794535850000000000) (34961367813003369024421) := rfl
  have hInt35 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34961367813003369024421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1608794535850000000000 : Int) * 34961367813003369024421 = (1608794535850000000000 : Int) * 34961367813003369024421 := rfl
  have hBridge38 : ((q11EdgeS003G021082F04AtanReduced - ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082F04AtanReduced * ((q11EdgeS003G021082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082F04AtanDown_exact : rdn q11EdgeS003G021082F04AtanRatio = q11EdgeS003G021082F04AtanDown := by
  have hBridge1 : q11EdgeS003G021082F04AtanRatio = N3.frac (1608794535850000000000) (34961367813003369024421) := rfl
  have hInt2 : 0 < (34961367813003369024421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50595511832 : Int) * 34961367813003369024421 ≤ (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23851966838644997550728 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 < ((50595511832 : Int)+1) * 34961367813003369024421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11109400974358371473692 rfl
  have hBridge5 : (rdn q11EdgeS003G021082F04AtanRatio) = N3.frac (50595511832) 1099511627776 := root129_rdn_cert (50595511832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50595511832 : Int) * 137438953472 = (6324438979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082F04AtanRatio) = q11EdgeS003G021082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082F04AtanUp_exact : rup q11EdgeS003G021082F04AtanRatio = q11EdgeS003G021082F04AtanUp := by
  have hBridge1 : q11EdgeS003G021082F04AtanRatio = N3.frac (1608794535850000000000) (34961367813003369024421) := rfl
  have hInt2 : 0 < (34961367813003369024421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50595511833 : Int)-1) * 34961367813003369024421 < (1608794535850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23851966838644997550727 rfl
  have hInt4 : (1608794535850000000000 : Int) * 1099511627776 ≤ (50595511833 : Int) * 34961367813003369024421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11109400974358371473693 rfl
  have hBridge5 : (rup q11EdgeS003G021082F04AtanRatio) = N3.frac (50595511833) 1099511627776 := root129_rup_cert (50595511833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082F04AtanUp = N3.frac (50595511833) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50595511833 : Int) * 1099511627776 = (50595511833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082F04AtanRatio) = q11EdgeS003G021082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082F04AtanH0 : Rat := ((8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G021082F04AtanH1 : Rat := ((146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G021082F04AtanH2 : Rat := ((4663757758818988365261493755637256933129280221847461339780956812542077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G021082F04AtanH3 : Rat := ((35266303772413968832812575006041975101488606959 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G021082F04AtanH4 : Rat := ((207424138490672538340655 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G021082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082F04AtanP1 : Rat := ((39998528399094562441 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G021082F04AtanP2 : Rat := ((1599882274093174220164643465973247878481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G021082F04AtanP3 : Rat := ((63992936575523819790461051745137785549725910242006234732121 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G021082F04AtanP4 : Rat := ((2559623290957546642479054320784332331047131186363927951621232986297767342867361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G021082F04AtanP5 : Rat := ((102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G021082F04AtanP6 : Rat := ((4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G021082F04AtanH6_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 6 0 = q11EdgeS003G021082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082F04AtanH5_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 5 1 = q11EdgeS003G021082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-39998528399094562441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH6)) = q11EdgeS003G021082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F04AtanDown ^ 2) 5 0 q11EdgeS003G021082F04AtanH6 q11EdgeS003G021082F04AtanH5 q11EdgeS003G021082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a81b557cd51400b8 : q11EdgeS003G021082F04AtanH4 = N3.frac (207424138490672538340655) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanH4_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 4 2 = q11EdgeS003G021082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH4 = N3.frac (207424138490672538340655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a81b557cd51400b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-39998528399094562441 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-39998528399094562441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH5) = N3.frac (-39998528399094562441) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-39998528399094562441 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207424138490672538340655 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH5)) = N3.frac (207424138490672538340655) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207424138490672538340655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207424138490672538340655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH5)) = q11EdgeS003G021082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F04AtanDown ^ 2) 4 1 q11EdgeS003G021082F04AtanH5 q11EdgeS003G021082F04AtanH4 q11EdgeS003G021082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28c298daeb93dd2d : q11EdgeS003G021082F04AtanH3 = N3.frac (35266303772413968832812575006041975101488606959) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanH3_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 3 3 = q11EdgeS003G021082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH3 = N3.frac (35266303772413968832812575006041975101488606959) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_28c298daeb93dd2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F04AtanH4 = N3.frac (207424138490672538340655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a81b557cd51400b8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-39998528399094562441 : Int) * (207424138490672538340655 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-8296660294076889054286105404718503426338855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH4) = N3.frac (-8296660294076889054286105404718503426338855) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-8296660294076889054286105404718503426338855 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35266303772413968832812575006041975101488606959 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH4)) = N3.frac (35266303772413968832812575006041975101488606959) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35266303772413968832812575006041975101488606959 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35266303772413968832812575006041975101488606959 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH4)) = q11EdgeS003G021082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F04AtanDown ^ 2) 3 2 q11EdgeS003G021082F04AtanH4 q11EdgeS003G021082F04AtanH3 q11EdgeS003G021082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4ebe1343f00e1b8 : q11EdgeS003G021082F04AtanH2 = N3.frac (4663757758818988365261493755637256933129280221847461339780956812542077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanH2_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 2 4 = q11EdgeS003G021082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH2 = N3.frac (4663757758818988365261493755637256933129280221847461339780956812542077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a4ebe1343f00e1b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F04AtanH3 = N3.frac (35266303772413968832812575006041975101488606959) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_28c298daeb93dd2d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-39998528399094562441 : Int) * (35266303772413968832812575006041975101488606959 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1410600252971995832913321637778816215671009871538568514048732626919 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH3) = N3.frac (-1410600252971995832913321637778816215671009871538568514048732626919) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1410600252971995832913321637778816215671009871538568514048732626919 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4663757758818988365261493755637256933129280221847461339780956812542077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH3)) = N3.frac (4663757758818988365261493755637256933129280221847461339780956812542077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4663757758818988365261493755637256933129280221847461339780956812542077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4663757758818988365261493755637256933129280221847461339780956812542077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH3)) = q11EdgeS003G021082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F04AtanDown ^ 2) 2 3 q11EdgeS003G021082F04AtanH3 q11EdgeS003G021082F04AtanH2 q11EdgeS003G021082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cad11967dd984cda : q11EdgeS003G021082F04AtanH1 = N3.frac (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanH1_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 1 5 = q11EdgeS003G021082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH1 = N3.frac (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cad11967dd984cda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F04AtanH2 = N3.frac (4663757758818988365261493755637256933129280221847461339780956812542077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a4ebe1343f00e1b8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39998528399094562441 : Int) * (4663757758818988365261493755637256933129280221847461339780956812542077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-186543447162618915146269055862987714235070475418135581151634106979799603948454281216329957 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH2) = N3.frac (-186543447162618915146269055862987714235070475418135581151634106979799603948454281216329957) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-186543447162618915146269055862987714235070475418135581151634106979799603948454281216329957 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH2)) = N3.frac (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH2)) = q11EdgeS003G021082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F04AtanDown ^ 2) 1 4 q11EdgeS003G021082F04AtanH2 q11EdgeS003G021082F04AtanH1 q11EdgeS003G021082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b8d2834f65b9ab8 : q11EdgeS003G021082F04AtanH0 = N3.frac (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanH0_exact : hsum (-q11EdgeS003G021082F04AtanDown ^ 2) 0 6 = q11EdgeS003G021082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge8 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (-39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082F04AtanH0 = N3.frac (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2b8d2834f65b9ab8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082F04AtanH1 = N3.frac (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cad11967dd984cda
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39998528399094562441 : Int) * (146861991094483095437357154076188998286667804192341637511644754580789600472717414196397668123 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-5874263521540254813444572035960056712738902040721680371640224268048136468269856712764572804504811941981418768243 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH1) = N3.frac (-5874263521540254813444572035960056712738902040721680371640224268048136468269856712764572804504811941981418768243) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-5874263521540254813444572035960056712738902040721680371640224268048136468269856712764572804504811941981418768243 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH1)) = N3.frac (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082F04AtanDown ^ 2)) * q11EdgeS003G021082F04AtanH1)) = q11EdgeS003G021082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082F04AtanDown ^ 2) 0 5 q11EdgeS003G021082F04AtanH1 q11EdgeS003G021082F04AtanH0 q11EdgeS003G021082F04AtanH1_exact hBridge33
theorem q11EdgeS003G021082F04AtanP0_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be78099cdc911e9a : q11EdgeS003G021082F04AtanP1 = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanP1_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP1 = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be78099cdc911e9a
  have hBridge2 : q11EdgeS003G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge10 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (39998528399094562441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04AtanP0 * (q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39998528399094562441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (39998528399094562441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F04AtanP0 * (q11EdgeS003G021082F04AtanDown ^ 2)) = q11EdgeS003G021082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04AtanDown ^ 2) 0 q11EdgeS003G021082F04AtanP0 q11EdgeS003G021082F04AtanP1 q11EdgeS003G021082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b8d95384d5c25b59 : q11EdgeS003G021082F04AtanP2 = N3.frac (1599882274093174220164643465973247878481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanP2_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP2 = N3.frac (1599882274093174220164643465973247878481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b8d95384d5c25b59
  have hBridge2 : q11EdgeS003G021082F04AtanP1 = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be78099cdc911e9a
  have hBridge3 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge10 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39998528399094562441 : Int) * (39998528399094562441 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1599882274093174220164643465973247878481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04AtanP1 * (q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (1599882274093174220164643465973247878481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1599882274093174220164643465973247878481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1599882274093174220164643465973247878481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F04AtanP1 * (q11EdgeS003G021082F04AtanDown ^ 2)) = q11EdgeS003G021082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04AtanDown ^ 2) 1 q11EdgeS003G021082F04AtanP1 q11EdgeS003G021082F04AtanP2 q11EdgeS003G021082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5127b1d729c69a0e : q11EdgeS003G021082F04AtanP3 = N3.frac (63992936575523819790461051745137785549725910242006234732121) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanP3_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP3 = N3.frac (63992936575523819790461051745137785549725910242006234732121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5127b1d729c69a0e
  have hBridge2 : q11EdgeS003G021082F04AtanP2 = N3.frac (1599882274093174220164643465973247878481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b8d95384d5c25b59
  have hBridge3 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge10 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1599882274093174220164643465973247878481 : Int) * (39998528399094562441 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (63992936575523819790461051745137785549725910242006234732121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04AtanP2 * (q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (63992936575523819790461051745137785549725910242006234732121) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63992936575523819790461051745137785549725910242006234732121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (63992936575523819790461051745137785549725910242006234732121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F04AtanP2 * (q11EdgeS003G021082F04AtanDown ^ 2)) = q11EdgeS003G021082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04AtanDown ^ 2) 2 q11EdgeS003G021082F04AtanP2 q11EdgeS003G021082F04AtanP3 q11EdgeS003G021082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_162c33fdcdd0f14f : q11EdgeS003G021082F04AtanP4 = N3.frac (2559623290957546642479054320784332331047131186363927951621232986297767342867361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanP4_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP4 = N3.frac (2559623290957546642479054320784332331047131186363927951621232986297767342867361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_162c33fdcdd0f14f
  have hBridge2 : q11EdgeS003G021082F04AtanP3 = N3.frac (63992936575523819790461051745137785549725910242006234732121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5127b1d729c69a0e
  have hBridge3 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge10 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63992936575523819790461051745137785549725910242006234732121 : Int) * (39998528399094562441 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2559623290957546642479054320784332331047131186363927951621232986297767342867361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04AtanP3 * (q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (2559623290957546642479054320784332331047131186363927951621232986297767342867361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2559623290957546642479054320784332331047131186363927951621232986297767342867361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2559623290957546642479054320784332331047131186363927951621232986297767342867361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F04AtanP3 * (q11EdgeS003G021082F04AtanDown ^ 2)) = q11EdgeS003G021082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04AtanDown ^ 2) 3 q11EdgeS003G021082F04AtanP3 q11EdgeS003G021082F04AtanP4 q11EdgeS003G021082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b7cc7277dc7dd0b : q11EdgeS003G021082F04AtanP5 = N3.frac (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanP5_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP5 = N3.frac (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9b7cc7277dc7dd0b
  have hBridge2 : q11EdgeS003G021082F04AtanP4 = N3.frac (2559623290957546642479054320784332331047131186363927951621232986297767342867361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_162c33fdcdd0f14f
  have hBridge3 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge10 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2559623290957546642479054320784332331047131186363927951621232986297767342867361 : Int) * (39998528399094562441 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04AtanP4 * (q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F04AtanP4 * (q11EdgeS003G021082F04AtanDown ^ 2)) = q11EdgeS003G021082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04AtanDown ^ 2) 4 q11EdgeS003G021082F04AtanP4 q11EdgeS003G021082F04AtanP5 q11EdgeS003G021082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9884eb5fdfb87c7 : q11EdgeS003G021082F04AtanP6 = N3.frac (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanP6_exact : (q11EdgeS003G021082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G021082F04AtanP6 = N3.frac (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e9884eb5fdfb87c7
  have hBridge2 : q11EdgeS003G021082F04AtanP5 = N3.frac (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9b7cc7277dc7dd0b
  have hBridge3 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6324438979 : Int) * (6324438979 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (39998528399094562441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082F04AtanDown ^ 2) = (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanDown) := pow_two q11EdgeS003G021082F04AtanDown
  have hBridge10 : (q11EdgeS003G021082F04AtanDown ^ 2) = N3.frac (39998528399094562441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102381164894349313508998952850439946365587509665035170533141584635280258632588945481476660595388201 : Int) * (39998528399094562441 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082F04AtanP5 * (q11EdgeS003G021082F04AtanDown ^ 2)) = N3.frac (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082F04AtanP5 * (q11EdgeS003G021082F04AtanDown ^ 2)) = q11EdgeS003G021082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082F04AtanDown ^ 2) 5 q11EdgeS003G021082F04AtanP5 q11EdgeS003G021082F04AtanP6 q11EdgeS003G021082F04AtanP5_exact hBridge19
def q11EdgeS003G021082F04AtanSeries : QI := ⟨((12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Rat) / (45045 * 2 ^ 481)), ((12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G021082F04AtanShifted : QI := ⟨((12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Rat) / (45045 * 2 ^ 481)), ((12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G021082F04AtanPositive : QI := ⟨((8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G021082F04AtanValue : QI := ⟨((419137245279 : Rat) / 274877906944), ((838274490559 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_38a117277e65e57d : q11EdgeS003G021082F04AtanSeries.lo = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d47c59a600ef9177 : q11EdgeS003G021082F04AtanSeries.hi = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanSeries_exact : atser q11EdgeS003G021082F04AtanRatio = q11EdgeS003G021082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082F04AtanRatio q11EdgeS003G021082F04AtanDown q11EdgeS003G021082F04AtanUp q11EdgeS003G021082F04AtanH0 q11EdgeS003G021082F04AtanP6 q11EdgeS003G021082F04AtanSeries
    q11EdgeS003G021082F04AtanDown_exact q11EdgeS003G021082F04AtanUp_exact q11EdgeS003G021082F04AtanH0_exact q11EdgeS003G021082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04AtanDown = N3.frac (6324438979) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G021082F04AtanUp = N3.frac (50595511833) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082F04AtanH0 = N3.frac (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2b8d2834f65b9ab8
  have hBridge7 : q11EdgeS003G021082F04AtanP6 = N3.frac (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e9884eb5fdfb87c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6324438979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6324438979 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6324438979 : Int) * (8327130586973263851054894902268094010340562890693822552077141309283674638082379238047393665304396109407808985675917 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (52664429267476859530463227588652729267034285010704927702865929911324766449441917066167256346208802654394695755995222136368743 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanH0) = N3.frac (52664429267476859530463227588652729267034285010704927702865929911324766449441917066167256346208802654394695755995222136368743) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6324438979 : Int) * (4095095931559014263880682135841669410795970350908835279216708461798584621881394038709715870114663559438448620629158641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) = N3.frac (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) / (13 : Rat)) = N3.frac (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((52664429267476859530463227588652729267034285010704927702865929911324766449441917066167256346208802654394695755995222136368743 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanH0) - ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) / (13 : Rat))) = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((52664429267476859530463227588652729267034285010704927702865929911324766449441917066167256346208802654394695755995222136368743 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (25899184332296146049303977905026026994069998303416145915368499583878101029656664773273961914968079414783407807595834413115067539 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12932438251833979045832952607065538061184963312507868087104643842480485424699962021778280273313972302552109229551271621470052880227260821747584037291 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanH0) + ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) / (13 : Rat))) = N3.frac (12932438251833979045832952607065538061184963312507868087104643842480485424699962021778280273313972302552109229551271621470052880227260821747584037291) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50595511833 : Int) * 137438953472 - (6324438979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G021082F04AtanUp - q11EdgeS003G021082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12932438251833979045832952607065538061184963312507868087104643842480485424699962021778280273313972302552109229551271621470052880227260821747584037291 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanH0) + ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F04AtanUp - q11EdgeS003G021082F04AtanDown)) = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082F04AtanSeries.lo = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_38a117277e65e57d
  have hBridge52 : q11EdgeS003G021082F04AtanSeries.hi = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d47c59a600ef9177
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanH0) - ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) / (13 : Rat))) = q11EdgeS003G021082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanH0) + ((q11EdgeS003G021082F04AtanDown * q11EdgeS003G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G021082F04AtanUp - q11EdgeS003G021082F04AtanDown)) = q11EdgeS003G021082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7a7ed3ebdeecb44 : q11EdgeS003G021082F04AtanShifted.lo = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1def711766414c47 : q11EdgeS003G021082F04AtanShifted.hi = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanShifted_exact : atanS q11EdgeS003G021082F04AtanReduced = q11EdgeS003G021082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082F04AtanReduced q11EdgeS003G021082F04AtanRatio q11EdgeS003G021082F04AtanIndex q11EdgeS003G021082F04AtanSeries q11EdgeS003G021082F04AtanShifted
    q11EdgeS003G021082F04AtanIndex_exact q11EdgeS003G021082F04AtanRatio_exact q11EdgeS003G021082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04AtanSeries.lo = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_38a117277e65e57d
  have hBridge5 : q11EdgeS003G021082F04AtanSeries.hi = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d47c59a600ef9177
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G021082F04AtanSeries.lo) = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G021082F04AtanSeries.hi) = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G021082F04AtanShifted.lo = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7a7ed3ebdeecb44
  have hBridge17 : q11EdgeS003G021082F04AtanShifted.hi = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1def711766414c47
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G021082F04AtanSeries.lo) = q11EdgeS003G021082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G021082F04AtanSeries.hi) = q11EdgeS003G021082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G021082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b4d2789f0ecaf9ce : q11EdgeS003G021082F04AtanPositive.lo = N3.frac (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6866e8e11be1b32d : q11EdgeS003G021082F04AtanPositive.hi = N3.frac (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082F04AtanPositive_exact : atanP q11EdgeS003G021082F04AtanMagnitude = q11EdgeS003G021082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082F04AtanMagnitude q11EdgeS003G021082F04AtanReduced q11EdgeS003G021082F04AtanShifted q11EdgeS003G021082F04AtanPositive
    q11EdgeS003G021082F04AtanReduced_exact q11EdgeS003G021082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04AtanMagnitude = N3.frac (34961367813003369024421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (34961367813003369024421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33352573277153369024420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082F04AtanShifted.lo = N3.frac (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7a7ed3ebdeecb44
  have hBridge24 : q11EdgeS003G021082F04AtanShifted.hi = N3.frac (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1def711766414c47
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12932438252089763814082137078821743459046800533210678830012145733303764534247554965005374097190755707859933290572244651046258036360198838391028937131 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F04AtanShifted.hi) = N3.frac (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12932438251833978866351605184253245939508396430677501018199555599806594231196259905503040137793285423763553158822481277021036773588128338860165992021 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F04AtanShifted.lo) = N3.frac (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082F04AtanPositive.lo = N3.frac (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b4d2789f0ecaf9ce
  have hBridge46 : q11EdgeS003G021082F04AtanPositive.hi = N3.frac (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6866e8e11be1b32d
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082F04AtanShifted.hi) = q11EdgeS003G021082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082F04AtanShifted.lo) = q11EdgeS003G021082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082F04AtanValue_exact : atanI q11EdgeS003G021082F04AtanArgument = q11EdgeS003G021082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082F04AtanArgument q11EdgeS003G021082F04AtanMagnitude q11EdgeS003G021082F04AtanPositive q11EdgeS003G021082F04AtanValue
    q11EdgeS003G021082F04AtanMagnitude_exact q11EdgeS003G021082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04AtanArgument = N3.frac (34961367813003369024421) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (34961367813003369024421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34961367813003369024421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082F04AtanPositive.lo = N3.frac (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b4d2789f0ecaf9ce
  have hBridge10 : q11EdgeS003G021082F04AtanPositive.hi = N3.frac (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6866e8e11be1b32d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676548981116 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 375834161572251118461310264874326080185453063752915644217129198386701102206542502519030596177915549541216830389869634315597020774039127667079737393967892858404864 rfl
  have hInt13 : (8179391719688040437510505973254937647093815000748265636373559224175689721658834402791156095275470819117046614516984480014600253388565944096214732431530563678637889 : Int) * 1099511627776 < ((1676548981116 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4988361221460886014663386360493150430527956487346618409221085113072835258539320166789410123903222902641339478828108321629435254024298458225477062606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G021082F04AtanPositive.lo) = N3.frac (1676548981116) 1099511627776 := root129_rdn_cert (1676548981116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676548981118 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 375837955058894209454092847405707952548473418957080020019462529228432042893135881203538953373075219715528666581638032325485348019222676629671643411404597911093247 rfl
  have hInt17 : (8179391719692919148240805418007789824144677209585650996599943313967189938294649113636446902220295680790012084180122170223686963439066968586840447415561008932319423 : Int) * 1099511627776 ≤ (1676548981118 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4988357427974242923670603777961768558164936132142454033418751782231104317852726788104901766708063232467027642636339923619546926779114909262885156588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G021082F04AtanPositive.hi) = N3.frac (1676548981118) 1099511627776 := root129_rup_cert (1676548981118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082F04AtanValue.lo = N3.frac (419137245279) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G021082F04AtanValue.hi = N3.frac (838274490559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676548981116 : Int) * 274877906944 = (419137245279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082F04AtanPositive.lo) = q11EdgeS003G021082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676548981118 : Int) * 549755813888 = (838274490559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082F04AtanPositive.hi) = q11EdgeS003G021082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082F04 : EV := ⟨⟨((1878177276457 : Rat) / 274877906944), ((7512709106193 : Rat) / 1099511627776)⟩, ⟨((4236008808485 : Rat) / 2199023255552), ((4236008808591 : Rat) / 2199023255552)⟩, ⟨((419137245279 : Rat) / 274877906944), ((838274490559 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G021082F04AtU_exact : edge q11EdgeS003G021082F04U q11EdgeS003G021082Y = q11EdgeS003G021082F04 := by
  refine q11Edge082_exact q11EdgeS003G021082F04U q11EdgeS003G021082Y q11EdgeS003G021082F04LogArgument q11EdgeS003G021082F04AtanArgument q11EdgeS003G021082F04LogValue q11EdgeS003G021082F04AtanValue q11EdgeS003G021082F04
    q11EdgeS003G021082F04LogArgument_exact q11EdgeS003G021082F04AtanArgument_exact q11EdgeS003G021082F04LogValue_exact q11EdgeS003G021082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082F04U = N3.frac (34961367813003369024421) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (34961367813003369024421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34961367813003369024421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082F04LogValue.lo = N3.frac (4236008808485) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082F04LogValue.hi = N3.frac (4236008808591) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4236008808485 : Int) * (2199023255552 : Int) = (4236008808485 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) = N3.frac (4236008808485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4236008808591 : Int) * (2199023255552 : Int) = (4236008808591 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) = N3.frac (4236008808591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082F04AtanValue.lo = N3.frac (419137245279) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G021082F04AtanValue.hi = N3.frac (838274490559) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4236008808485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2036985552933 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) - (1 : Rat)) = N3.frac (2036985552933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34961367813003369024421 : Int) * (2036985552933 : Int) * (11212181385576430849884201943040000 : Int) = (71215801145864656599602055465176793 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) - (1 : Rat))) = N3.frac (71215801145864656599602055465176793) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (419137245279 : Int) * (2189879176870396650368008192 : Int) = (1053602671837619388675234375 : Int) * 1019741956549881329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.lo) = N3.frac (1053602671837619388675234375) (2189879176870396650368008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((71215801145864656599602055465176793 : Int) * 2189879176870396650368008192 + (1053602671837619388675234375 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (76610246825673267869619255465176793 : Int) * 11212181385576430849884201943040000 * 2189879176870396650368008192 := rfl
  have hBridge57 : ((q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.lo)) = N3.frac (76610246825673267869619255465176793) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4236008808591 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2036985553039 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) - (1 : Rat)) = N3.frac (2036985553039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34961367813003369024421 : Int) * (2036985553039 : Int) * (11212181385576430849884201943040000 : Int) = (71215801149570561587780412581765419 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) - (1 : Rat))) = N3.frac (71215801149570561587780412581765419) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (838274490559 : Int) * (4379758353740793300736016384 : Int) = (2107205343677752518812734375 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.hi) = N3.frac (2107205343677752518812734375) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71215801149570561587780412581765419 : Int) * 4379758353740793300736016384 + (2107205343677752518812734375 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (76610246829385608035941012581765419 : Int) * 11212181385576430849884201943040000 * 4379758353740793300736016384 := rfl
  have hBridge77 : ((q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.hi)) = N3.frac (76610246829385608035941012581765419) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7512709105828 : Int) * 11212181385576430849884201943040000 ≤ (76610246825673267869619255465176793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1897755869130437030301167012282368 rfl
  have hInt80 : (76610246825673267869619255465176793 : Int) * 1099511627776 < ((7512709105828 : Int)+1) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9314425516445993819583034930757631 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.lo))) = N3.frac (7512709105828) 1099511627776 := root129_rdn_cert (7512709105828 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7512709106193 : Int)-1) * 11212181385576430849884201943040000 < (76610246829385608035941012581765419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2424910649971349497324045172998143 rfl
  have hInt84 : (76610246829385608035941012581765419 : Int) * 1099511627776 ≤ (7512709106193 : Int) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8787270735605081352560156770041856 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.hi))) = N3.frac (7512709106193) 1099511627776 := root129_rup_cert (7512709106193 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082F04.g.lo = N3.frac (1878177276457) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7512709105828 : Int) * 274877906944 = (1878177276457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.lo))) = q11EdgeS003G021082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082F04.g.hi = N3.frac (7512709106193) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7512709106193 : Int) * 1099511627776 = (7512709106193 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082F04AtanValue.hi))) = q11EdgeS003G021082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082F04.l.lo = N3.frac (4236008808485) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4236008808485 : Int) * 2199023255552 = (4236008808485 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.lo) = q11EdgeS003G021082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082F04.l.hi = N3.frac (4236008808591) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4236008808591 : Int) * 2199023255552 = (4236008808591 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082F04LogValue.hi) = q11EdgeS003G021082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082F04.a.lo = N3.frac (419137245279) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419137245279 : Int) * 274877906944 = (419137245279 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G021082F04AtanValue.lo = q11EdgeS003G021082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082F04.a.hi = N3.frac (838274490559) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838274490559 : Int) * 549755813888 = (838274490559 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G021082F04AtanValue.hi = q11EdgeS003G021082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082F04_exact : edge (q11EdgeS003G021082X + frequencyEdge 4) q11EdgeS003G021082Y = q11EdgeS003G021082F04 := by
  rw [q11EdgeS003G021082F04U_exact]
  exact q11EdgeS003G021082F04AtU_exact

end Li2Lean.P0.Q11Data
end
