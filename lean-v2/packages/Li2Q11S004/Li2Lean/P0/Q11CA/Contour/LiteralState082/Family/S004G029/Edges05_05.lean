/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P05U : Rat := ((199921695030768858773 : Rat) / 194642074687115822500)
def q11EdgeS004G029082P05LogArgument : Rat := ((71426790216898263044838345640192819065529 : Rat) / 37885537238504774011359883529851506250000)
def q11EdgeS004G029082P05AtanArgument : Rat := ((199921695030768858773 : Rat) / 177364331456250000000)
theorem q11EdgeS004G029082P05U_exact : q11EdgeS004G029082X - pinnedEdge 5 = q11EdgeS004G029082P05U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (28 : Int) * 389284149374231645000) * (194642074687115822500 : Int) = (199921695030768858773 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 5) = N3.frac (199921695030768858773) (194642074687115822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P05U = N3.frac (199921695030768858773) (194642074687115822500) := rfl
  have hInt9 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199921695030768858773 : Int) * 194642074687115822500 = (199921695030768858773 : Int) * 194642074687115822500 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 5) = q11EdgeS004G029082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P05LogArgument_exact : q11EdgeS004G029082P05U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P05LogArgument := by
  have hBridge1 : q11EdgeS004G029082P05U = N3.frac (199921695030768858773) (194642074687115822500) := rfl
  have hInt2 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199921695030768858773 : Int) * (199921695030768858773 : Int) * (37885537238504774011359883529851506250000 : Int) = (39968684143975749799174283140192819065529 : Int) * 194642074687115822500 * 194642074687115822500 := rfl
  have hBridge6 : (q11EdgeS004G029082P05U * q11EdgeS004G029082P05U) = N3.frac (39968684143975749799174283140192819065529) (37885537238504774011359883529851506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05U ^ 2) = (q11EdgeS004G029082P05U * q11EdgeS004G029082P05U) := pow_two q11EdgeS004G029082P05U
  have hBridge8 : (q11EdgeS004G029082P05U ^ 2) = N3.frac (39968684143975749799174283140192819065529) (37885537238504774011359883529851506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39968684143975749799174283140192819065529 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 37885537238504774011359883529851506250000) * (37885537238504774011359883529851506250000 : Int) = (71426790216898263044838345640192819065529 : Int) * 37885537238504774011359883529851506250000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P05U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (71426790216898263044838345640192819065529) (37885537238504774011359883529851506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P05LogArgument = N3.frac (71426790216898263044838345640192819065529) (37885537238504774011359883529851506250000) := rfl
  have hInt23 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71426790216898263044838345640192819065529 : Int) * 37885537238504774011359883529851506250000 = (71426790216898263044838345640192819065529 : Int) * 37885537238504774011359883529851506250000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P05U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P05AtanArgument_exact : q11EdgeS004G029082P05U / q11EdgeS004G029082Y = q11EdgeS004G029082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P05U = N3.frac (199921695030768858773) (194642074687115822500) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199921695030768858773 : Int) * 77856829874846329 * (177364331456250000000 : Int) = (199921695030768858773 : Int) * 194642074687115822500 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P05U / q11EdgeS004G029082Y) = N3.frac (199921695030768858773) (177364331456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P05AtanArgument = N3.frac (199921695030768858773) (177364331456250000000) := rfl
  have hInt10 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199921695030768858773 : Int) * 177364331456250000000 = (199921695030768858773 : Int) * 177364331456250000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P05U / q11EdgeS004G029082Y) = q11EdgeS004G029082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P05LogK : Int := 1
def q11EdgeS004G029082P05LogDown : Rat := ((518235929213 : Rat) / 549755813888)
def q11EdgeS004G029082P05LogUp : Rat := ((1036471858427 : Rat) / 1099511627776)
def q11EdgeS004G029082P05LogY : Rat := ((-31519884675 : Rat) / 1067991743101)
theorem q11EdgeS004G029082P05LogK_exact : logRed q11EdgeS004G029082P05LogArgument = q11EdgeS004G029082P05LogK := by
  have hBridge1 : q11EdgeS004G029082P05LogArgument = N3.frac (71426790216898263044838345640192819065529) (37885537238504774011359883529851506250000) := rfl
  have hInt2 : (37885537238504774011359883529851506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10295172608400752235115383792076161766569 : Int) * 71426790216898263044838345640192819065529 + (-19409811441175167475333587299874447992546 : Int) * 37885537238504774011359883529851506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P05LogArgument.num = (71426790216898263044838345640192819065529 : Int) ∧ q11EdgeS004G029082P05LogArgument.den = (37885537238504774011359883529851506250000 : Nat) := N3.canonical hInt2 (10295172608400752235115383792076161766569) (-19409811441175167475333587299874447992546) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 71426790216898263044838345640192819065529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (71426790216898263044838345640192819065529 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 71426790216898263044838345640192819065529 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 37885537238504774011359883529851506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37885537238504774011359883529851506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37885537238504774011359883529851506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75771074477009548022719767059703012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71426790216898263044838345640192819065529 : Int) * 1 * (75771074477009548022719767059703012500000 : Int) = (71426790216898263044838345640192819065529 : Int) * 37885537238504774011359883529851506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P05LogArgument / pow2z (1 : Int)) = N3.frac (71426790216898263044838345640192819065529) (75771074477009548022719767059703012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (75771074477009548022719767059703012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75771074477009548022719767059703012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (71426790216898263044838345640192819065529 : Int) * 3 ≤ (4 : Int) * 75771074477009548022719767059703012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88803927257343402956364031318233592803413 rfl
  have hBridge42 : (q11EdgeS004G029082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (75771074477009548022719767059703012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75771074477009548022719767059703012499999 rfl
  have hInt45 : (2 : Int) * 75771074477009548022719767059703012500000 ≤ (71426790216898263044838345640192819065529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62738221696675693089075502801172432196587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 71426790216898263044838345640192819065529 : Int) - (Nat.log2 37885537238504774011359883529851506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G029082P05LogDown_exact : rdn (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK) = q11EdgeS004G029082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogArgument = N3.frac (71426790216898263044838345640192819065529) (37885537238504774011359883529851506250000) := rfl
  have hInt10 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75771074477009548022719767059703012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71426790216898263044838345640192819065529 : Int) * 1 * (75771074477009548022719767059703012500000 : Int) = (71426790216898263044838345640192819065529 : Int) * 37885537238504774011359883529851506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK) = N3.frac (71426790216898263044838345640192819065529) (75771074477009548022719767059703012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (75771074477009548022719767059703012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1036471858426 : Int) * 75771074477009548022719767059703012500000 ≤ (71426790216898263044838345640192819065529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75739052162584854255120239740329675533504 rfl
  have hInt18 : (71426790216898263044838345640192819065529 : Int) * 1099511627776 < ((1036471858426 : Int)+1) * 75771074477009548022719767059703012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32022314424693767599527319373336966495 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK)) = N3.frac (1036471858426) 1099511627776 := root129_rdn_cert (1036471858426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P05LogDown = N3.frac (518235929213) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036471858426 : Int) * 549755813888 = (518235929213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK)) = q11EdgeS004G029082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P05LogUp_exact : rup (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK) = q11EdgeS004G029082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogArgument = N3.frac (71426790216898263044838345640192819065529) (37885537238504774011359883529851506250000) := rfl
  have hInt10 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75771074477009548022719767059703012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71426790216898263044838345640192819065529 : Int) * 1 * (75771074477009548022719767059703012500000 : Int) = (71426790216898263044838345640192819065529 : Int) * 37885537238504774011359883529851506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK) = N3.frac (71426790216898263044838345640192819065529) (75771074477009548022719767059703012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (75771074477009548022719767059703012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1036471858427 : Int)-1) * 75771074477009548022719767059703012500000 < (71426790216898263044838345640192819065529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75739052162584854255120239740329675533503 rfl
  have hInt18 : (71426790216898263044838345640192819065529 : Int) * 1099511627776 ≤ (1036471858427 : Int) * 75771074477009548022719767059703012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32022314424693767599527319373336966496 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK)) = N3.frac (1036471858427) 1099511627776 := root129_rup_cert (1036471858427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P05LogUp = N3.frac (1036471858427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036471858427 : Int) * 1099511627776 = (1036471858427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P05LogArgument / pow2z q11EdgeS004G029082P05LogK)) = q11EdgeS004G029082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P05LogY_exact : logCoordinate q11EdgeS004G029082P05LogDown = q11EdgeS004G029082P05LogY := by
  have hBridge1 : q11EdgeS004G029082P05LogDown = N3.frac (518235929213) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((518235929213 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-31519884675 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P05LogDown - (1 : Rat)) = N3.frac (-31519884675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((518235929213 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1067991743101 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P05LogDown + (1 : Rat)) = N3.frac (1067991743101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-31519884675 : Int) * 549755813888 * (1067991743101 : Int) = (-31519884675 : Int) * 549755813888 * (1067991743101 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P05LogDown - (1 : Rat)) / (q11EdgeS004G029082P05LogDown + (1 : Rat))) = N3.frac (-31519884675) (1067991743101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P05LogDown = ((q11EdgeS004G029082P05LogDown - (1 : Rat)) / (q11EdgeS004G029082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P05LogDown = N3.frac (-31519884675) (1067991743101) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt23 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-31519884675 : Int) * 1067991743101 = (-31519884675 : Int) * 1067991743101 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P05LogDown = q11EdgeS004G029082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P05LogH0 : Rat := ((148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452 : Rat) / 148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077)
def q11EdgeS004G029082P05LogH1 : Rat := ((130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677 : Rat) / 390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031)
def q11EdgeS004G029082P05LogH2 : Rat := ((114332157097448726732985925551218482476933336763906980039291918617804109152 : Rat) / 571305098608475892314298144703763518035083334914713642918657205965324311385)
def q11EdgeS004G029082P05LogH3 : Rat := ((14320513667409783061014607593738526626051188663911 : Rat) / 100175681457640289792351166273773434054258080694877)
def q11EdgeS004G029082P05LogH4 : Rat := ((12555611524820363890758836 : Rat) / 112920029969859325728523899)
def q11EdgeS004G029082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P05LogP1 : Rat := ((993503129925299855625 : Rat) / 1140606363331912381096201)
def q11EdgeS004G029082P05LogP2 : Rat := ((987048469171367245509551324069645844140625 : Rat) / 1300982876073250516783781380178875766938416632401)
def q11EdgeS004G029082P05LogP3 : Rat := ((980635743509729201640993815503127929795728140543826564697265625 : Rat) / 1483909347035002317699475700529255891000216454323931540048460275234608601)
def q11EdgeS004G029082P05LogP4 : Rat := ((974264680493539515663266251433264398105910398639535837847006765481060229644775390625 : Rat) / 1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801)
def q11EdgeS004G029082P05LogP5 : Rat := ((967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625 : Rat) / 1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001)
def q11EdgeS004G029082P05LogP6 : Rat := ((961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625 : Rat) / 2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201)
theorem q11EdgeS004G029082P05LogH6_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 6 0 = q11EdgeS004G029082P05LogH6 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P05LogH5_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 5 1 = q11EdgeS004G029082P05LogH5 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (993503129925299855625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1140606363331912381096201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH6)) = q11EdgeS004G029082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 5 0 q11EdgeS004G029082P05LogH6 q11EdgeS004G029082P05LogH5 q11EdgeS004G029082P05LogH6_exact hBridge32
theorem q11EdgeS004G029082P05LogH4_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 4 2 = q11EdgeS004G029082P05LogH4 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH4 = N3.frac (12555611524820363890758836) (112920029969859325728523899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12546669996651036192058211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (993503129925299855625 : Int) * (1 : Int) * (12546669996651036192058211 : Int) = (993503129925299855625 : Int) * 1140606363331912381096201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH5) = N3.frac (993503129925299855625) (12546669996651036192058211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12546669996651036192058211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112920029969859325728523899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12546669996651036192058211 + (993503129925299855625 : Int) * 9) * (112920029969859325728523899 : Int) = (12555611524820363890758836 : Int) * 9 * 12546669996651036192058211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH5)) = N3.frac (12555611524820363890758836) (112920029969859325728523899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112920029969859325728523899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112920029969859325728523899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12555611524820363890758836 : Int) * 112920029969859325728523899 = (12555611524820363890758836 : Int) * 112920029969859325728523899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH5)) = q11EdgeS004G029082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 4 1 q11EdgeS004G029082P05LogH5 q11EdgeS004G029082P05LogH4 q11EdgeS004G029082P05LogH5_exact hBridge32
theorem q11EdgeS004G029082P05LogH3_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 3 3 = q11EdgeS004G029082P05LogH3 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH3 = N3.frac (14320513667409783061014607593738526626051188663911) (100175681457640289792351166273773434054258080694877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P05LogH4 = N3.frac (12555611524820363890758836) (112920029969859325728523899) := rfl
  have hInt19 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112920029969859325728523899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14310811636805755684621595181967633436322582956411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (993503129925299855625 : Int) * (12555611524820363890758836 : Int) * (14310811636805755684621595181967633436322582956411 : Int) = (1386004372003910913287487395841884246943672500 : Int) * 1140606363331912381096201 * 112920029969859325728523899 := rfl
  have hBridge23 : ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH4) = N3.frac (1386004372003910913287487395841884246943672500) (14310811636805755684621595181967633436322582956411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14310811636805755684621595181967633436322582956411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100175681457640289792351166273773434054258080694877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14310811636805755684621595181967633436322582956411 + (1386004372003910913287487395841884246943672500 : Int) * 7) * (100175681457640289792351166273773434054258080694877 : Int) = (14320513667409783061014607593738526626051188663911 : Int) * 7 * 14310811636805755684621595181967633436322582956411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH4)) = N3.frac (14320513667409783061014607593738526626051188663911) (100175681457640289792351166273773434054258080694877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100175681457640289792351166273773434054258080694877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100175681457640289792351166273773434054258080694877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14320513667409783061014607593738526626051188663911 : Int) * 100175681457640289792351166273773434054258080694877 = (14320513667409783061014607593738526626051188663911 : Int) * 100175681457640289792351166273773434054258080694877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH4)) = q11EdgeS004G029082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 3 2 q11EdgeS004G029082P05LogH4 q11EdgeS004G029082P05LogH3 q11EdgeS004G029082P05LogH4_exact hBridge32
theorem q11EdgeS004G029082P05LogH2_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 2 4 = q11EdgeS004G029082P05LogH2 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH2 = N3.frac (114332157097448726732985925551218482476933336763906980039291918617804109152) (571305098608475892314298144703763518035083334914713642918657205965324311385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P05LogH3 = N3.frac (14320513667409783061014607593738526626051188663911) (100175681457640289792351166273773434054258080694877) := rfl
  have hInt19 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100175681457640289792351166273773434054258080694877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114261019721695178462859628940752703607016666982942728583731441193064862277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (993503129925299855625 : Int) * (14320513667409783061014607593738526626051188663911 : Int) * (114261019721695178462859628940752703607016666982942728583731441193064862277 : Int) = (14227475150709654025259322093155773983333956192850291112095484947849375 : Int) * 1140606363331912381096201 * 100175681457640289792351166273773434054258080694877 := rfl
  have hBridge23 : ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH3) = N3.frac (14227475150709654025259322093155773983333956192850291112095484947849375) (114261019721695178462859628940752703607016666982942728583731441193064862277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114261019721695178462859628940752703607016666982942728583731441193064862277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (571305098608475892314298144703763518035083334914713642918657205965324311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114261019721695178462859628940752703607016666982942728583731441193064862277 + (14227475150709654025259322093155773983333956192850291112095484947849375 : Int) * 5) * (571305098608475892314298144703763518035083334914713642918657205965324311385 : Int) = (114332157097448726732985925551218482476933336763906980039291918617804109152 : Int) * 5 * 114261019721695178462859628940752703607016666982942728583731441193064862277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH3)) = N3.frac (114332157097448726732985925551218482476933336763906980039291918617804109152) (571305098608475892314298144703763518035083334914713642918657205965324311385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (571305098608475892314298144703763518035083334914713642918657205965324311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (571305098608475892314298144703763518035083334914713642918657205965324311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114332157097448726732985925551218482476933336763906980039291918617804109152 : Int) * 571305098608475892314298144703763518035083334914713642918657205965324311385 = (114332157097448726732985925551218482476933336763906980039291918617804109152 : Int) * 571305098608475892314298144703763518035083334914713642918657205965324311385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH3)) = q11EdgeS004G029082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 2 3 q11EdgeS004G029082P05LogH3 q11EdgeS004G029082P05LogH2 q11EdgeS004G029082P05LogH3_exact hBridge32
theorem q11EdgeS004G029082P05LogH1_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 1 5 = q11EdgeS004G029082P05LogH1 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH1 = N3.frac (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677) (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P05LogH2 = N3.frac (114332157097448726732985925551218482476933336763906980039291918617804109152) (571305098608475892314298144703763518035083334914713642918657205965324311385) := rfl
  have hInt19 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (571305098608475892314298144703763518035083334914713642918657205965324311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130326846175358656823466080343715941117423558757918029771877277919259227328300056051010184352909677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (993503129925299855625 : Int) * (114332157097448726732985925551218482476933336763906980039291918617804109152 : Int) * (130326846175358656823466080343715941117423558757918029771877277919259227328300056051010184352909677 : Int) = (22717871185485279276370318089993713388232880155618065566873939486497661335170585672175468236000 : Int) * 1140606363331912381096201 * 571305098608475892314298144703763518035083334914713642918657205965324311385 := rfl
  have hBridge23 : ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH2) = N3.frac (22717871185485279276370318089993713388232880155618065566873939486497661335170585672175468236000) (130326846175358656823466080343715941117423558757918029771877277919259227328300056051010184352909677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130326846175358656823466080343715941117423558757918029771877277919259227328300056051010184352909677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130326846175358656823466080343715941117423558757918029771877277919259227328300056051010184352909677 + (22717871185485279276370318089993713388232880155618065566873939486497661335170585672175468236000 : Int) * 3) * (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 : Int) = (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677 : Int) * 3 * 130326846175358656823466080343715941117423558757918029771877277919259227328300056051010184352909677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH2)) = N3.frac (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677) (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677 : Int) * 390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 = (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677 : Int) * 390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH2)) = q11EdgeS004G029082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 1 4 q11EdgeS004G029082P05LogH2 q11EdgeS004G029082P05LogH1 q11EdgeS004G029082P05LogH2_exact hBridge32
theorem q11EdgeS004G029082P05LogH0_exact : hsum (q11EdgeS004G029082P05LogY ^ 2) 0 6 = q11EdgeS004G029082P05LogH0 := by
  have hBridge1 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt2 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge6 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge8 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P05LogH0 = N3.frac (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452) (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P05LogH1 = N3.frac (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677) (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031) := rfl
  have hInt19 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (993503129925299855625 : Int) * (130394999788915112661295191297985922257588257398384883968577899737718720312305567808026710757617677 : Int) * (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) = (43182613472298659474429782989359878398132602645727223466834984104659778538676098697744101752307295288459534632349294375 : Int) * 1140606363331912381096201 * 390980538526075970470398241031147823352270676273754089315631833757777681984900168153030553058729031 := rfl
  have hBridge23 : ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH1) = N3.frac (43182613472298659474429782989359878398132602645727223466834984104659778538676098697744101752307295288459534632349294375) (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 + (43182613472298659474429782989359878398132602645727223466834984104659778538676098697744101752307295288459534632349294375 : Int) * 1) * (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) = (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452 : Int) * 1 * 148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH1)) = N3.frac (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452) (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452 : Int) * 148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 = (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452 : Int) * 148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P05LogY ^ 2) * q11EdgeS004G029082P05LogH1)) = q11EdgeS004G029082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 0 5 q11EdgeS004G029082P05LogH1 q11EdgeS004G029082P05LogH0 q11EdgeS004G029082P05LogH1_exact hBridge32
theorem q11EdgeS004G029082P05LogP0_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P05LogP0 := by
  have hBridge1 : q11EdgeS004G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P05LogP1_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P05LogP1 := by
  have hBridge1 : q11EdgeS004G029082P05LogP1 = N3.frac (993503129925299855625) (1140606363331912381096201) := rfl
  have hBridge2 : q11EdgeS004G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt4 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge8 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge10 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (993503129925299855625 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1 * 1140606363331912381096201 := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogP0 * (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (993503129925299855625 : Int) * 1140606363331912381096201 = (993503129925299855625 : Int) * 1140606363331912381096201 := rfl
  have hBridge19 : (q11EdgeS004G029082P05LogP0 * (q11EdgeS004G029082P05LogY ^ 2)) = q11EdgeS004G029082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 0 q11EdgeS004G029082P05LogP0 q11EdgeS004G029082P05LogP1 q11EdgeS004G029082P05LogP0_exact hBridge19
theorem q11EdgeS004G029082P05LogP2_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P05LogP2 := by
  have hBridge1 : q11EdgeS004G029082P05LogP2 = N3.frac (987048469171367245509551324069645844140625) (1300982876073250516783781380178875766938416632401) := rfl
  have hBridge2 : q11EdgeS004G029082P05LogP1 = N3.frac (993503129925299855625) (1140606363331912381096201) := rfl
  have hBridge3 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt4 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge8 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge10 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge9.trans hBridge8
  have hInt11 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1300982876073250516783781380178875766938416632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (993503129925299855625 : Int) * (993503129925299855625 : Int) * (1300982876073250516783781380178875766938416632401 : Int) = (987048469171367245509551324069645844140625 : Int) * 1140606363331912381096201 * 1140606363331912381096201 := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogP1 * (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (987048469171367245509551324069645844140625) (1300982876073250516783781380178875766938416632401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1300982876073250516783781380178875766938416632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1300982876073250516783781380178875766938416632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (987048469171367245509551324069645844140625 : Int) * 1300982876073250516783781380178875766938416632401 = (987048469171367245509551324069645844140625 : Int) * 1300982876073250516783781380178875766938416632401 := rfl
  have hBridge19 : (q11EdgeS004G029082P05LogP1 * (q11EdgeS004G029082P05LogY ^ 2)) = q11EdgeS004G029082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 1 q11EdgeS004G029082P05LogP1 q11EdgeS004G029082P05LogP2 q11EdgeS004G029082P05LogP1_exact hBridge19
theorem q11EdgeS004G029082P05LogP3_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P05LogP3 := by
  have hBridge1 : q11EdgeS004G029082P05LogP3 = N3.frac (980635743509729201640993815503127929795728140543826564697265625) (1483909347035002317699475700529255891000216454323931540048460275234608601) := rfl
  have hBridge2 : q11EdgeS004G029082P05LogP2 = N3.frac (987048469171367245509551324069645844140625) (1300982876073250516783781380178875766938416632401) := rfl
  have hBridge3 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt4 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge8 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge10 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge9.trans hBridge8
  have hInt11 : (1300982876073250516783781380178875766938416632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1483909347035002317699475700529255891000216454323931540048460275234608601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (987048469171367245509551324069645844140625 : Int) * (993503129925299855625 : Int) * (1483909347035002317699475700529255891000216454323931540048460275234608601 : Int) = (980635743509729201640993815503127929795728140543826564697265625 : Int) * 1300982876073250516783781380178875766938416632401 * 1140606363331912381096201 := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogP2 * (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (980635743509729201640993815503127929795728140543826564697265625) (1483909347035002317699475700529255891000216454323931540048460275234608601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1483909347035002317699475700529255891000216454323931540048460275234608601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1483909347035002317699475700529255891000216454323931540048460275234608601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (980635743509729201640993815503127929795728140543826564697265625 : Int) * 1483909347035002317699475700529255891000216454323931540048460275234608601 = (980635743509729201640993815503127929795728140543826564697265625 : Int) * 1483909347035002317699475700529255891000216454323931540048460275234608601 := rfl
  have hBridge19 : (q11EdgeS004G029082P05LogP2 * (q11EdgeS004G029082P05LogY ^ 2)) = q11EdgeS004G029082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 2 q11EdgeS004G029082P05LogP2 q11EdgeS004G029082P05LogP3 q11EdgeS004G029082P05LogP2_exact hBridge19
theorem q11EdgeS004G029082P05LogP4_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P05LogP4 := by
  have hBridge1 : q11EdgeS004G029082P05LogP4 = N3.frac (974264680493539515663266251433264398105910398639535837847006765481060229644775390625) (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801) := rfl
  have hBridge2 : q11EdgeS004G029082P05LogP3 = N3.frac (980635743509729201640993815503127929795728140543826564697265625) (1483909347035002317699475700529255891000216454323931540048460275234608601) := rfl
  have hBridge3 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt4 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge8 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge10 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge9.trans hBridge8
  have hInt11 : (1483909347035002317699475700529255891000216454323931540048460275234608601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (980635743509729201640993815503127929795728140543826564697265625 : Int) * (993503129925299855625 : Int) * (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 : Int) = (974264680493539515663266251433264398105910398639535837847006765481060229644775390625 : Int) * 1483909347035002317699475700529255891000216454323931540048460275234608601 * 1140606363331912381096201 := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogP3 * (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (974264680493539515663266251433264398105910398639535837847006765481060229644775390625) (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (974264680493539515663266251433264398105910398639535837847006765481060229644775390625 : Int) * 1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 = (974264680493539515663266251433264398105910398639535837847006765481060229644775390625 : Int) * 1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 := rfl
  have hBridge19 : (q11EdgeS004G029082P05LogP3 * (q11EdgeS004G029082P05LogY ^ 2)) = q11EdgeS004G029082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 3 q11EdgeS004G029082P05LogP3 q11EdgeS004G029082P05LogP4 q11EdgeS004G029082P05LogP3_exact hBridge19
theorem q11EdgeS004G029082P05LogP5_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P05LogP5 := by
  have hBridge1 : q11EdgeS004G029082P05LogP5 = N3.frac (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625) (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001) := rfl
  have hBridge2 : q11EdgeS004G029082P05LogP4 = N3.frac (974264680493539515663266251433264398105910398639535837847006765481060229644775390625) (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801) := rfl
  have hBridge3 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt4 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge8 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge10 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge9.trans hBridge8
  have hInt11 : (1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (974264680493539515663266251433264398105910398639535837847006765481060229644775390625 : Int) * (993503129925299855625 : Int) * (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 : Int) = (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625 : Int) * 1692556443835826711993065978489817417109396866985948438595808804146223731536364364298833563024801 * 1140606363331912381096201 := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogP4 * (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625) (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625 : Int) * 1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 = (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625 : Int) * 1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 := rfl
  have hBridge19 : (q11EdgeS004G029082P05LogP4 * (q11EdgeS004G029082P05LogY ^ 2)) = q11EdgeS004G029082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 4 q11EdgeS004G029082P05LogP4 q11EdgeS004G029082P05LogP5 q11EdgeS004G029082P05LogP4_exact hBridge19
theorem q11EdgeS004G029082P05LogP6_exact : (q11EdgeS004G029082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P05LogP6 := by
  have hBridge1 : q11EdgeS004G029082P05LogP6 = N3.frac (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625) (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201) := rfl
  have hBridge2 : q11EdgeS004G029082P05LogP5 = N3.frac (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625) (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001) := rfl
  have hBridge3 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hInt4 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge8 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge10 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge9.trans hBridge8
  have hInt11 : (1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967935009446003741297808398747501602769658151331867613328986551966451299327566173250374779605865478515625 : Int) * (993503129925299855625 : Int) * (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 : Int) = (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625 : Int) * 1930540650137576514477927106478777026594298156941186397590881834939085993158272153466309948899556579044950349557729881001 * 1140606363331912381096201 := rfl
  have hBridge15 : (q11EdgeS004G029082P05LogP5 * (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625) (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625 : Int) * 2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 = (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625 : Int) * 2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 := rfl
  have hBridge19 : (q11EdgeS004G029082P05LogP5 * (q11EdgeS004G029082P05LogY ^ 2)) = q11EdgeS004G029082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05LogY ^ 2) 5 q11EdgeS004G029082P05LogP5 q11EdgeS004G029082P05LogP6 q11EdgeS004G029082P05LogP5_exact hBridge19
def q11EdgeS004G029082P05LogPositive : QI := ⟨((174301063767 : Rat) / 274877906944), ((348602127535 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P05LogPositive_exact : logPos q11EdgeS004G029082P05LogArgument q11EdgeS004G029082P05LogK = q11EdgeS004G029082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P05LogArgument q11EdgeS004G029082P05LogK q11EdgeS004G029082P05LogDown q11EdgeS004G029082P05LogUp q11EdgeS004G029082P05LogY q11EdgeS004G029082P05LogH0 q11EdgeS004G029082P05LogP6 q11EdgeS004G029082P05LogPositive
    q11EdgeS004G029082P05LogDown_exact q11EdgeS004G029082P05LogUp_exact q11EdgeS004G029082P05LogY_exact q11EdgeS004G029082P05LogH0_exact q11EdgeS004G029082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P05LogDown = N3.frac (518235929213) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P05LogUp = N3.frac (1036471858427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P05LogY = N3.frac (-31519884675) (1067991743101) := rfl
  have hBridge7 : q11EdgeS004G029082P05LogH0 = N3.frac (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452) (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077) := rfl
  have hBridge8 : q11EdgeS004G029082P05LogP6 = N3.frac (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625) (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (518235929213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518235929212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1067991743101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067991743100 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-31519884675 : Int) * 1 < (0 : Int) * 1067991743101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31519884674 rfl
  have hBridge16 : q11EdgeS004G029082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082P05LogY) = N3.frac (31519884675) (1067991743101) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-31519884675) (1067991743101))
  have hInt18 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-31519884675 : Int) * (148694812674065690274274816981855190926159090687117079837964736274414281251725631915603610167018163881749636450577550131452 : Int) * (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) = (-4686843347257278920819411350524807185542640979160796864715416174086327298227406562721325125478070014182998878145380717287398130298100 : Int) * 1067991743101 * 148651630060593391614800387198865831047760958084471352614497901290309621473186955816905866065265856586461176915945200837077 := rfl
  have hBridge22 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0) = N3.frac (-4686843347257278920819411350524807185542640979160796864715416174086327298227406562721325125478070014182998878145380717287398130298100) (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4686843347257278920819411350524807185542640979160796864715416174086327298227406562721325125478070014182998878145380717287398130298100 : Int) * (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) = (-9373686694514557841638822701049614371085281958321593729430832348172654596454813125442650250956140028365997756290761434574796260596200 : Int) * 1 * 158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) = N3.frac (-9373686694514557841638822701049614371085281958321593729430832348172654596454813125442650250956140028365997756290761434574796260596200) (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2351703881248813267055468116539323066829283884264635389298793409131057009719111299647104716252079336043050739487996199698599501885505247340097176125832240301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31519884675 : Int) * (961646461448879398019849438054194484774146103480786778814091749852515051070176536190194083652318260204804234564304351806640625 : Int) * (2351703881248813267055468116539323066829283884264635389298793409131057009719111299647104716252079336043050739487996199698599501885505247340097176125832240301 : Int) = (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * 1067991743101 * 2201986950217846941803056220273806357116779171761668472890866622897738527559421129685272465775858359796035469113731357114165099698691745663177201 := rfl
  have hBridge32 : ((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) = N3.frac (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875) (2351703881248813267055468116539323066829283884264635389298793409131057009719111299647104716252079336043050739487996199698599501885505247340097176125832240301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1067991743101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-31519884675 : Int) * (-31519884675 : Int) * (1140606363331912381096201 : Int) = (993503129925299855625 : Int) * 1067991743101 * 1067991743101 := rfl
  have hBridge37 : (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) = N3.frac (993503129925299855625) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082P05LogY ^ 2) = (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogY) := pow_two q11EdgeS004G029082P05LogY
  have hBridge39 : (q11EdgeS004G029082P05LogY ^ 2) = N3.frac (993503129925299855625) (1140606363331912381096201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1140606363331912381096201 - (993503129925299855625 : Int) * 1) * (1140606363331912381096201 : Int) = (1139612860201987081240576 : Int) * 1 * 1140606363331912381096201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2)) = N3.frac (1139612860201987081240576) (1140606363331912381096201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2351703881248813267055468116539323066829283884264635389298793409131057009719111299647104716252079336043050739487996199698599501885505247340097176125832240301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1140606363331912381096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2349655475031042342446873776771393206313707026631866831079646033007464905881825598912155392153566772942233217848124657921567590423680587491325141857574322176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1139612860201987081240576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * 1140606363331912381096201 * (2349655475031042342446873776771393206313707026631866831079646033007464905881825598912155392153566772942233217848124657921567590423680587491325141857574322176 : Int) = (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * 2351703881248813267055468116539323066829283884264635389298793409131057009719111299647104716252079336043050739487996199698599501885505247340097176125832240301 * (1139612860201987081240576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))) = N3.frac (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875) (2349655475031042342446873776771393206313707026631866831079646033007464905881825598912155392153566772942233217848124657921567590423680587491325141857574322176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2349655475031042342446873776771393206313707026631866831079646033007464905881825598912155392153566772942233217848124657921567590423680587491325141857574322176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * (1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 : Int) = (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * 1 * 2349655475031042342446873776771393206313707026631866831079646033007464905881825598912155392153566772942233217848124657921567590423680587491325141857574322176 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2)))) = N3.frac (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875) (1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G029082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G029082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1036471858427 : Int) * 549755813888 - (518235929213 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G029082P05LogUp - q11EdgeS004G029082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1036471858426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (518235929213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1036471858426 : Int) = (1 : Int) * 1099511627776 * (518235929213 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082P05LogUp - q11EdgeS004G029082P05LogDown) / q11EdgeS004G029082P05LogDown) = N3.frac (1) (1036471858426) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9373686694514557841638822701049614371085281958321593729430832348172654596454813125442650250956140028365997756290761434574796260596200 : Int) * 1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 - (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * 158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777) * (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) = (-5341186952286522597050977951367217604735443043695621605886009999236440196138006479759138456607997556874500386424818355541702002345167488553941382176779689975 : Int) * 158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 * 1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) = N3.frac (-5341186952286522597050977951367217604735443043695621605886009999236440196138006479759138456607997556874500386424818355541702002345167488553941382176779689975) (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5341186952286522597050977951367217604735443043695621605886009999236440196138006479759138456607997556874500386424818355541702002345167488553941382176779689975 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776) * (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 : Int) = (27352385596373656943542073388305861062974745737232010055177368311032038218666046304294405264798346407871147149169005294125271868314173458620174032745291847037613068939544221 : Int) * 90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogK : Rat) * L2.lo)) = N3.frac (27352385596373656943542073388305861062974745737232010055177368311032038218666046304294405264798346407871147149169005294125271868314173458620174032745291847037613068939544221) (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9373686694514557841638822701049614371085281958321593729430832348172654596454813125442650250956140028365997756290761434574796260596200 : Int) * 1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 + (30310985562990512033569077648331766560102128603315015346484905220220222668433699752605881382588374358052071354418522040545940399169921875 : Int) * 158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777) * (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) = (-5341186952286522592383086174666678751565805085852529555630282194325927832779331075845224165669207794973194653506208704401683013764715094309866560704611721225 : Int) * 158758713503218146561092182674686445630927190807808357878856827282944009677140436476553167303475326406754554051524258402985389539755777 * 1174827737515521171223436888385696603156853513315933415539823016503732452940912799456077696076783386471116608924062328960783795211840293745662570928787161088 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) = N3.frac (-5341186952286522592383086174666678751565805085852529555630282194325927832779331075845224165669207794973194653506208704401683013764715094309866560704611721225) (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1036471858426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5341186952286522592383086174666678751565805085852529555630282194325927832779331075845224165669207794973194653506208704401683013764715094309866560704611721225 : Int) * 1036471858426 + (1 : Int) * 90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776) * (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) = (-5341186952199244066629312666796774650365288466199497316183666038354708120389370748144433676905564745453368345146536895998436807199406238394465401787226890249 : Int) * 90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 * 1036471858426 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogUp - q11EdgeS004G029082P05LogDown) / q11EdgeS004G029082P05LogDown)) = N3.frac (-5341186952199244066629312666796774650365288466199497316183666038354708120389370748144433676905564745453368345146536895998436807199406238394465401787226890249) (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5341186952199244066629312666796774650365288466199497316183666038354708120389370748144433676905564745453368345146536895998436807199406238394465401787226890249 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776) * (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 : Int) = (27352385596415274590003620772739196407553660006632522239389777178585300427959984990610653290014870101422806744599471841281387006383762143412433407659873385402221842152700259 : Int) * 90461735788695130184204640405698638443077720525326872996566372270787398876450285558117982597912320758275978887152799329980352231311702618416017961516611403776 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogUp - q11EdgeS004G029082P05LogDown) / q11EdgeS004G029082P05LogDown)) + ((q11EdgeS004G029082P05LogK : Rat) * L2.hi)) = N3.frac (27352385596415274590003620772739196407553660006632522239389777178585300427959984990610653290014870101422806744599471841281387006383762143412433407659873385402221842152700259) (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (697204255068 : Int) * 43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 ≤ (27352385596373656943542073388305861062974745737232010055177368311032038218666046304294405264798346407871147149169005294125271868314173458620174032745291847037613068939544221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51638560334828674233488368447674260597026233576890817858116826541953709507934281959498224942969183329232059652408828368170358502160442840954715831964927369172567243882496 rfl
  have hInt115 : (27352385596373656943542073388305861062974745737232010055177368311032038218666046304294405264798346407871147149169005294125271868314173458620174032745291847037613068939544221 : Int) * 1099511627776 < ((697204255068 : Int)+1) * 43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43083878459268485813321367171684199081477234728588404304558556962857860360454703408640888679731713795432430846590342927336877359217729492850887344980323072630827432756117503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogK : Rat) * L2.lo))) = N3.frac (697204255068) 1099511627776 := root129_rdn_cert (697204255068 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((697204255070 : Int)-1) * 43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 < (27352385596415274590003620772739196407553660006632522239389777178585300427959984990610653290014870101422806744599471841281387006383762143412433407659873385402221842152700259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675207745873565436730420903151686553833704622918438196985565156866660281462219914124572469325322722569453840144076124031563819510352224276920860168862152376793726906793983 rfl
  have hInt119 : (27352385596415274590003620772739196407553660006632522239389777178585300427959984990610653290014870101422806744599471841281387006383762143412433407659873385402221842152700259 : Int) * 1099511627776 ≤ (697204255070 : Int) * 43135517019603314487554855540131873342074260962165295122416673789399814069962637690600386904674682978761662906242751755705047717719889935691842060812288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40460309273729749050824434636980186788240556339246856925431108632533153788500417776475814435349360256192209066098675631673483898209537711414921200643425847623206273093206016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogUp - q11EdgeS004G029082P05LogDown) / q11EdgeS004G029082P05LogDown)) + ((q11EdgeS004G029082P05LogK : Rat) * L2.hi))) = N3.frac (697204255070) 1099511627776 := root129_rup_cert (697204255070 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082P05LogPositive.lo = N3.frac (174301063767) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G029082P05LogPositive.hi = N3.frac (348602127535) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (697204255068 : Int) * 274877906944 = (174301063767 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogK : Rat) * L2.lo))) = q11EdgeS004G029082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (697204255070 : Int) * 549755813888 = (348602127535 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082P05LogY * q11EdgeS004G029082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P05LogY) * q11EdgeS004G029082P05LogP6) / ((1 : Rat) - (q11EdgeS004G029082P05LogY ^ 2))))) + ((q11EdgeS004G029082P05LogUp - q11EdgeS004G029082P05LogDown) / q11EdgeS004G029082P05LogDown)) + ((q11EdgeS004G029082P05LogK : Rat) * L2.hi))) = q11EdgeS004G029082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082P05LogValue : QI := ⟨((174301063767 : Rat) / 274877906944), ((348602127535 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P05LogValue_exact : logI q11EdgeS004G029082P05LogArgument = q11EdgeS004G029082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P05LogArgument q11EdgeS004G029082P05LogK q11EdgeS004G029082P05LogPositive q11EdgeS004G029082P05LogValue q11EdgeS004G029082P05LogK_exact q11EdgeS004G029082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P05LogArgument = N3.frac (71426790216898263044838345640192819065529) (37885537238504774011359883529851506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37885537238504774011359883529851506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37885537238504774011359883529851506249999 rfl
  have hInt7 : (0 : Int) * 37885537238504774011359883529851506250000 < (71426790216898263044838345640192819065529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71426790216898263044838345640192819065528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P05LogPositive.lo = N3.frac (174301063767) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G029082P05LogPositive.hi = N3.frac (348602127535) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G029082P05LogValue.lo = N3.frac (174301063767) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G029082P05LogValue.hi = N3.frac (348602127535) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (174301063767 : Int) * 274877906944 = (174301063767 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G029082P05LogPositive.lo = q11EdgeS004G029082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (348602127535 : Int) * 549755813888 = (348602127535 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G029082P05LogPositive.hi = q11EdgeS004G029082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P05AtanMagnitude : Rat := ((199921695030768858773 : Rat) / 177364331456250000000)
def q11EdgeS004G029082P05AtanReduced : Rat := ((177364331456250000000 : Rat) / 199921695030768858773)
def q11EdgeS004G029082P05AtanRatio : Rat := ((109692240732693423681 : Rat) / 1331779774491825435092)
def q11EdgeS004G029082P05AtanDown : Rat := ((5660090001 : Rat) / 68719476736)
def q11EdgeS004G029082P05AtanUp : Rat := ((90561440017 : Rat) / 1099511627776)
def q11EdgeS004G029082P05AtanIndex : Nat := 3
theorem q11EdgeS004G029082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P05AtanArgument = q11EdgeS004G029082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P05AtanArgument = N3.frac (199921695030768858773) (177364331456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt5 : (0 : Int) * 177364331456250000000 ≤ (199921695030768858773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199921695030768858773 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P05AtanMagnitude = N3.frac (199921695030768858773) (177364331456250000000) := rfl
  have hInt8 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199921695030768858773 : Int) * 177364331456250000000 = (199921695030768858773 : Int) * 177364331456250000000 := rfl
  have hBridge11 : q11EdgeS004G029082P05AtanArgument = q11EdgeS004G029082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P05AtanMagnitude = q11EdgeS004G029082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P05AtanMagnitude = N3.frac (199921695030768858773) (177364331456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt5 : (1 : Int) * 177364331456250000000 < (199921695030768858773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22557363574518858772 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 177364331456250000000 * (199921695030768858773 : Int) = (177364331456250000000 : Int) * 1 * (199921695030768858773 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082P05AtanMagnitude) = N3.frac (177364331456250000000) (199921695030768858773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082P05AtanReduced = N3.frac (177364331456250000000) (199921695030768858773) := rfl
  have hInt14 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (177364331456250000000 : Int) * 199921695030768858773 = (177364331456250000000 : Int) * 199921695030768858773 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082P05AtanMagnitude) = q11EdgeS004G029082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082P05AtanIndex_exact : atIdx q11EdgeS004G029082P05AtanReduced = q11EdgeS004G029082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P05AtanReduced = N3.frac (177364331456250000000) (199921695030768858773) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199921695030768858773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199921695030768858772 rfl
  have hInt12 : (1 : Int) * 199921695030768858773 ≤ (177364331456250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218992956619231141227 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (199921695030768858773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199921695030768858772 rfl
  have hInt24 : (3 : Int) * 199921695030768858773 ≤ (177364331456250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 819149566557693423681 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (199921695030768858773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199921695030768858772 rfl
  have hInt36 : (5 : Int) * 199921695030768858773 ≤ (177364331456250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419306176496155706135 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P05AtanIndex]
theorem q11EdgeS004G029082P05AtanRatio_exact : (q11EdgeS004G029082P05AtanReduced - (q11EdgeS004G029082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P05AtanReduced * ((q11EdgeS004G029082P05AtanIndex : Rat) / 4)) = q11EdgeS004G029082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P05AtanReduced = N3.frac (177364331456250000000) (199921695030768858773) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799686780123075435092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((177364331456250000000 : Int) * 4 - (3 : Int) * 199921695030768858773) * (799686780123075435092 : Int) = (109692240732693423681 : Int) * 199921695030768858773 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P05AtanReduced - ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (109692240732693423681) (799686780123075435092) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177364331456250000000 : Int) * (3 : Int) * (199921695030768858773 : Int) = (133023248592187500000 : Int) * 199921695030768858773 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P05AtanReduced * ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (133023248592187500000) (199921695030768858773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199921695030768858773 + (133023248592187500000 : Int) * 1) * (199921695030768858773 : Int) = (332944943622956358773 : Int) * 1 * 199921695030768858773 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P05AtanReduced * ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (332944943622956358773) (199921695030768858773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799686780123075435092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199921695030768858773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1331779774491825435092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (332944943622956358773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (109692240732693423681 : Int) * 199921695030768858773 * (1331779774491825435092 : Int) = (109692240732693423681 : Int) * 799686780123075435092 * (332944943622956358773 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P05AtanReduced - ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P05AtanReduced * ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (109692240732693423681) (1331779774491825435092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P05AtanRatio = N3.frac (109692240732693423681) (1331779774491825435092) := rfl
  have hInt35 : (1331779774491825435092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1331779774491825435092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (109692240732693423681 : Int) * 1331779774491825435092 = (109692240732693423681 : Int) * 1331779774491825435092 := rfl
  have hBridge38 : ((q11EdgeS004G029082P05AtanReduced - ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P05AtanReduced * ((q11EdgeS004G029082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P05AtanDown_exact : rdn q11EdgeS004G029082P05AtanRatio = q11EdgeS004G029082P05AtanDown := by
  have hBridge1 : q11EdgeS004G029082P05AtanRatio = N3.frac (109692240732693423681) (1331779774491825435092) := rfl
  have hInt2 : 0 < (1331779774491825435092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90561440016 : Int) * 1331779774491825435092 ≤ (109692240732693423681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237141149839476321984 rfl
  have hInt4 : (109692240732693423681 : Int) * 1099511627776 < ((90561440016 : Int)+1) * 1331779774491825435092 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1094638624652349113107 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P05AtanRatio) = N3.frac (90561440016) 1099511627776 := root129_rdn_cert (90561440016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90561440016 : Int) * 68719476736 = (5660090001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P05AtanRatio) = q11EdgeS004G029082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P05AtanUp_exact : rup q11EdgeS004G029082P05AtanRatio = q11EdgeS004G029082P05AtanUp := by
  have hBridge1 : q11EdgeS004G029082P05AtanRatio = N3.frac (109692240732693423681) (1331779774491825435092) := rfl
  have hInt2 : 0 < (1331779774491825435092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90561440017 : Int)-1) * 1331779774491825435092 < (109692240732693423681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237141149839476321983 rfl
  have hInt4 : (109692240732693423681 : Int) * 1099511627776 ≤ (90561440017 : Int) * 1331779774491825435092 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1094638624652349113108 rfl
  have hBridge5 : (rup q11EdgeS004G029082P05AtanRatio) = N3.frac (90561440017) 1099511627776 := root129_rup_cert (90561440017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P05AtanUp = N3.frac (90561440017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90561440017 : Int) * 1099511627776 = (90561440017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P05AtanRatio) = q11EdgeS004G029082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P05AtanH0 : Rat := ((902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037 : Rat) / (385 * 2 ^ 360))
def q11EdgeS004G029082P05AtanH1 : Rat := ((190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS004G029082P05AtanH2 : Rat := ((8069958415973009998679017009218448538895929298223430451844731588797 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G029082P05AtanH3 : Rat := ((244021023106213169393000505838218364009636295 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G029082P05AtanH4 : Rat := ((51657701742191315730647 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G029082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P05AtanP1 : Rat := ((32036618819420180001 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G029082P05AtanP2 : Rat := ((1026344945380827247815984628871240360001 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G029082P05AtanP3 : Rat := ((32880621792404186949346010748679257314255473862155460540001 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G029082P05AtanP4 : Rat := ((1053383946908773266573425620758494568014546371993075361361063894150672080720001 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G029082P05AtanP5 : Rat := ((33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G029082P05AtanP6 : Rat := ((1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G029082P05AtanH6_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 6 0 = q11EdgeS004G029082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P05AtanH5_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 5 1 = q11EdgeS004G029082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-32036618819420180001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH6)) = q11EdgeS004G029082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P05AtanDown ^ 2) 5 0 q11EdgeS004G029082P05AtanH6 q11EdgeS004G029082P05AtanH5 q11EdgeS004G029082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ba5055a2f11e2d88 : q11EdgeS004G029082P05AtanH4 = N3.frac (51657701742191315730647) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanH4_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 4 2 = q11EdgeS004G029082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH4 = N3.frac (51657701742191315730647) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ba5055a2f11e2d88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32036618819420180001 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-32036618819420180001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH5) = N3.frac (-32036618819420180001) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-32036618819420180001 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51657701742191315730647 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH5)) = N3.frac (51657701742191315730647) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51657701742191315730647 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51657701742191315730647 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH5)) = q11EdgeS004G029082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P05AtanDown ^ 2) 4 1 q11EdgeS004G029082P05AtanH5 q11EdgeS004G029082P05AtanH4 q11EdgeS004G029082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d896efcbce2aee12 : q11EdgeS004G029082P05AtanH3 = N3.frac (244021023106213169393000505838218364009636295) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanH3_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 3 3 = q11EdgeS004G029082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH3 = N3.frac (244021023106213169393000505838218364009636295) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d896efcbce2aee12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P05AtanH4 = N3.frac (51657701742191315730647) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ba5055a2f11e2d88
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32036618819420180001 : Int) * (51657701742191315730647 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-183882011089097880556056451559087508021183 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH4) = N3.frac (-183882011089097880556056451559087508021183) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-183882011089097880556056451559087508021183 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244021023106213169393000505838218364009636295 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH4)) = N3.frac (244021023106213169393000505838218364009636295) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244021023106213169393000505838218364009636295 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244021023106213169393000505838218364009636295 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH4)) = q11EdgeS004G029082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P05AtanDown ^ 2) 3 2 q11EdgeS004G029082P05AtanH4 q11EdgeS004G029082P05AtanH3 q11EdgeS004G029082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_402735707d4704b8 : q11EdgeS004G029082P05AtanH2 = N3.frac (8069958415973009998679017009218448538895929298223430451844731588797) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanH2_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 2 4 = q11EdgeS004G029082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH2 = N3.frac (8069958415973009998679017009218448538895929298223430451844731588797) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_402735707d4704b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P05AtanH3 = N3.frac (244021023106213169393000505838218364009636295) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d896efcbce2aee12
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-32036618819420180001 : Int) * (244021023106213169393000505838218364009636295 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-7817608501178675412134224484834949931798609523770222947442736295 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH3) = N3.frac (-7817608501178675412134224484834949931798609523770222947442736295) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-7817608501178675412134224484834949931798609523770222947442736295 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8069958415973009998679017009218448538895929298223430451844731588797 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH3)) = N3.frac (8069958415973009998679017009218448538895929298223430451844731588797) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8069958415973009998679017009218448538895929298223430451844731588797 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8069958415973009998679017009218448538895929298223430451844731588797 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH3)) = q11EdgeS004G029082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P05AtanDown ^ 2) 2 3 q11EdgeS004G029082P05AtanH3 q11EdgeS004G029082P05AtanH2 q11EdgeS004G029082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ddb9a65242be827 : q11EdgeS004G029082P05AtanH1 = N3.frac (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanH1_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 1 5 = q11EdgeS004G029082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH1 = N3.frac (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0ddb9a65242be827
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P05AtanH2 = N3.frac (8069958415973009998679017009218448538895929298223430451844731588797) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_402735707d4704b8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-32036618819420180001 : Int) * (8069958415973009998679017009218448538895929298223430451844731588797 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-258534181661099197455048859215166804308788806754249955391730051589137289541568455048797 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH2) = N3.frac (-258534181661099197455048859215166804308788806754249955391730051589137289541568455048797) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-258534181661099197455048859215166804308788806754249955391730051589137289541568455048797 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH2)) = N3.frac (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH2)) = q11EdgeS004G029082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P05AtanDown ^ 2) 1 4 q11EdgeS004G029082P05AtanH2 q11EdgeS004G029082P05AtanH1 q11EdgeS004G029082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e62cd655295e3e36 : q11EdgeS004G029082P05AtanH0 = N3.frac (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanH0_exact : hsum (-q11EdgeS004G029082P05AtanDown ^ 2) 0 6 = q11EdgeS004G029082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge8 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (-32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P05AtanH0 = N3.frac (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e62cd655295e3e36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P05AtanH1 = N3.frac (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0ddb9a65242be827
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-32036618819420180001 : Int) * (190693843472784559637457018958880523025749251636716121348403440949098994481200644215080169 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-2036395324849258625651690603540987600334293577894608696043137987806382782285601852208656902315531146875166723 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH1) = N3.frac (-2036395324849258625651690603540987600334293577894608696043137987806382782285601852208656902315531146875166723) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-2036395324849258625651690603540987600334293577894608696043137987806382782285601852208656902315531146875166723 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH1)) = N3.frac (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P05AtanDown ^ 2)) * q11EdgeS004G029082P05AtanH1)) = q11EdgeS004G029082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P05AtanDown ^ 2) 0 5 q11EdgeS004G029082P05AtanH1 q11EdgeS004G029082P05AtanH0 q11EdgeS004G029082P05AtanH1_exact hBridge33
theorem q11EdgeS004G029082P05AtanP0_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0692917c8ab5db6d : q11EdgeS004G029082P05AtanP1 = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanP1_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP1 = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0692917c8ab5db6d
  have hBridge2 : q11EdgeS004G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge10 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (32036618819420180001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05AtanP0 * (q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32036618819420180001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (32036618819420180001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P05AtanP0 * (q11EdgeS004G029082P05AtanDown ^ 2)) = q11EdgeS004G029082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05AtanDown ^ 2) 0 q11EdgeS004G029082P05AtanP0 q11EdgeS004G029082P05AtanP1 q11EdgeS004G029082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2ff584e485aaa550 : q11EdgeS004G029082P05AtanP2 = N3.frac (1026344945380827247815984628871240360001) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanP2_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP2 = N3.frac (1026344945380827247815984628871240360001) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2ff584e485aaa550
  have hBridge2 : q11EdgeS004G029082P05AtanP1 = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0692917c8ab5db6d
  have hBridge3 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge10 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32036618819420180001 : Int) * (32036618819420180001 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1026344945380827247815984628871240360001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05AtanP1 * (q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (1026344945380827247815984628871240360001) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1026344945380827247815984628871240360001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1026344945380827247815984628871240360001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P05AtanP1 * (q11EdgeS004G029082P05AtanDown ^ 2)) = q11EdgeS004G029082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05AtanDown ^ 2) 1 q11EdgeS004G029082P05AtanP1 q11EdgeS004G029082P05AtanP2 q11EdgeS004G029082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8bea53a983468bc : q11EdgeS004G029082P05AtanP3 = N3.frac (32880621792404186949346010748679257314255473862155460540001) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanP3_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP3 = N3.frac (32880621792404186949346010748679257314255473862155460540001) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f8bea53a983468bc
  have hBridge2 : q11EdgeS004G029082P05AtanP2 = N3.frac (1026344945380827247815984628871240360001) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2ff584e485aaa550
  have hBridge3 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge10 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1026344945380827247815984628871240360001 : Int) * (32036618819420180001 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (32880621792404186949346010748679257314255473862155460540001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05AtanP2 * (q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (32880621792404186949346010748679257314255473862155460540001) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32880621792404186949346010748679257314255473862155460540001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (32880621792404186949346010748679257314255473862155460540001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P05AtanP2 * (q11EdgeS004G029082P05AtanDown ^ 2)) = q11EdgeS004G029082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05AtanDown ^ 2) 2 q11EdgeS004G029082P05AtanP2 q11EdgeS004G029082P05AtanP3 q11EdgeS004G029082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_810f603011e6edf4 : q11EdgeS004G029082P05AtanP4 = N3.frac (1053383946908773266573425620758494568014546371993075361361063894150672080720001) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanP4_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP4 = N3.frac (1053383946908773266573425620758494568014546371993075361361063894150672080720001) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_810f603011e6edf4
  have hBridge2 : q11EdgeS004G029082P05AtanP3 = N3.frac (32880621792404186949346010748679257314255473862155460540001) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f8bea53a983468bc
  have hBridge3 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge10 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32880621792404186949346010748679257314255473862155460540001 : Int) * (32036618819420180001 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1053383946908773266573425620758494568014546371993075361361063894150672080720001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05AtanP3 * (q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (1053383946908773266573425620758494568014546371993075361361063894150672080720001) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1053383946908773266573425620758494568014546371993075361361063894150672080720001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1053383946908773266573425620758494568014546371993075361361063894150672080720001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P05AtanP3 * (q11EdgeS004G029082P05AtanDown ^ 2)) = q11EdgeS004G029082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05AtanDown ^ 2) 3 q11EdgeS004G029082P05AtanP3 q11EdgeS004G029082P05AtanP4 q11EdgeS004G029082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_324de1c45af46cac : q11EdgeS004G029082P05AtanP5 = N3.frac (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanP5_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP5 = N3.frac (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_324de1c45af46cac
  have hBridge2 : q11EdgeS004G029082P05AtanP4 = N3.frac (1053383946908773266573425620758494568014546371993075361361063894150672080720001) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_810f603011e6edf4
  have hBridge3 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge10 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1053383946908773266573425620758494568014546371993075361361063894150672080720001 : Int) * (32036618819420180001 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05AtanP4 * (q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P05AtanP4 * (q11EdgeS004G029082P05AtanDown ^ 2)) = q11EdgeS004G029082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05AtanDown ^ 2) 4 q11EdgeS004G029082P05AtanP4 q11EdgeS004G029082P05AtanP5 q11EdgeS004G029082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c1623f9d316b8ad : q11EdgeS004G029082P05AtanP6 = N3.frac (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanP6_exact : (q11EdgeS004G029082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P05AtanP6 = N3.frac (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9c1623f9d316b8ad
  have hBridge2 : q11EdgeS004G029082P05AtanP5 = N3.frac (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_324de1c45af46cac
  have hBridge3 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5660090001 : Int) * (5660090001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (32036618819420180001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P05AtanDown ^ 2) = (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanDown) := pow_two q11EdgeS004G029082P05AtanDown
  have hBridge10 : (q11EdgeS004G029082P05AtanDown ^ 2) = N3.frac (32036618819420180001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33746859977612713375975823185345939375667821635088379322063681782538612391097564395326421100900001 : Int) * (32036618819420180001 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P05AtanP5 * (q11EdgeS004G029082P05AtanDown ^ 2)) = N3.frac (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P05AtanP5 * (q11EdgeS004G029082P05AtanDown ^ 2)) = q11EdgeS004G029082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P05AtanDown ^ 2) 5 q11EdgeS004G029082P05AtanP5 q11EdgeS004G029082P05AtanP6 q11EdgeS004G029082P05AtanP5_exact hBridge19
def q11EdgeS004G029082P05AtanSeries : QI := ⟨((313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391 : Rat) / (5005 * 2 ^ 468)), ((313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS004G029082P05AtanShifted : QI := ⟨((263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431 : Rat) / (477313995361328125 * 2 ^ 468)), ((263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G029082P05AtanPositive : QI := ⟨((307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431 : Rat) / (477313995361328125 * 2 ^ 468)), ((307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G029082P05AtanValue : QI := ⟨((464607197569 : Rat) / 549755813888), ((232303598785 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_43e065120ae7e491 : q11EdgeS004G029082P05AtanSeries.lo = N3.frac (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7107ae3c197fb86 : q11EdgeS004G029082P05AtanSeries.hi = N3.frac (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanSeries_exact : atser q11EdgeS004G029082P05AtanRatio = q11EdgeS004G029082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P05AtanRatio q11EdgeS004G029082P05AtanDown q11EdgeS004G029082P05AtanUp q11EdgeS004G029082P05AtanH0 q11EdgeS004G029082P05AtanP6 q11EdgeS004G029082P05AtanSeries
    q11EdgeS004G029082P05AtanDown_exact q11EdgeS004G029082P05AtanUp_exact q11EdgeS004G029082P05AtanH0_exact q11EdgeS004G029082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P05AtanDown = N3.frac (5660090001) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G029082P05AtanUp = N3.frac (90561440017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P05AtanH0 = N3.frac (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e62cd655295e3e36
  have hBridge7 : q11EdgeS004G029082P05AtanP6 = N3.frac (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9c1623f9d316b8ad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (5660090001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5660090001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5660090001 : Int) * (902152499043076534111798339160353767939303487751808541526263886052094091886838648881315457475820419520419799037 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (5106264339210879559003925195609925097535926045928437495559199500330861134599870660033483456585631855799153319851753129037 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanH0) = N3.frac (5106264339210879559003925195609925097535926045928437495559199500330861134599870660033483456585631855799153319851753129037) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5660090001 : Int) * (1081135289455125127693580249432600481189747325279621768387735066569537072456233575509408764887737489887221402521080001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) = N3.frac (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) / (13 : Rat)) = N3.frac (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5106264339210879559003925195609925097535926045928437495559199500330861134599870660033483456585631855799153319851753129037 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanH0) - ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) / (13 : Rat))) = N3.frac (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5106264339210879559003925195609925097535926045928437495559199500330861134599870660033483456585631855799153319851753129037 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (6119323041573194473462281761704547907009877419531681700313357141327306155008340170861283031562842854023500478082761105381170001 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (313477470386108021860696039751534260710530244465113786838629706445067973867792432940411560775809282828523081394784390153300902411108612610430161 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanH0) + ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) / (13 : Rat))) = N3.frac (313477470386108021860696039751534260710530244465113786838629706445067973867792432940411560775809282828523081394784390153300902411108612610430161) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90561440017 : Int) * 68719476736 - (5660090001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS004G029082P05AtanUp - q11EdgeS004G029082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((313477470386108021860696039751534260710530244465113786838629706445067973867792432940411560775809282828523081394784390153300902411108612610430161 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanH0) + ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P05AtanUp - q11EdgeS004G029082P05AtanDown)) = N3.frac (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082P05AtanSeries.lo = N3.frac (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43e065120ae7e491
  have hBridge52 : q11EdgeS004G029082P05AtanSeries.hi = N3.frac (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7107ae3c197fb86
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanH0) - ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) / (13 : Rat))) = q11EdgeS004G029082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanH0) + ((q11EdgeS004G029082P05AtanDown * q11EdgeS004G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P05AtanUp - q11EdgeS004G029082P05AtanDown)) = q11EdgeS004G029082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_68c16e379dbe0bbd : q11EdgeS004G029082P05AtanShifted.lo = N3.frac (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f36ed968e8debaab : q11EdgeS004G029082P05AtanShifted.hi = N3.frac (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanShifted_exact : atanS q11EdgeS004G029082P05AtanReduced = q11EdgeS004G029082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P05AtanReduced q11EdgeS004G029082P05AtanRatio q11EdgeS004G029082P05AtanIndex q11EdgeS004G029082P05AtanSeries q11EdgeS004G029082P05AtanShifted
    q11EdgeS004G029082P05AtanIndex_exact q11EdgeS004G029082P05AtanRatio_exact q11EdgeS004G029082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P05AtanSeries.lo = N3.frac (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43e065120ae7e491
  have hBridge9 : q11EdgeS004G029082P05AtanSeries.hi = N3.frac (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7107ae3c197fb86
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (313477470386103309981954028391789694753573731963225389233016667050158732582793610914672204353877719640588778005786792057932778685057469109529391 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P05AtanSeries.lo) = N3.frac (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (313477470389577324815464709344581751458439277949038628729193696934750036443036477851803349836638050804160886041878750906016358630359616525407441 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P05AtanSeries.hi) = N3.frac (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P05AtanShifted.lo = N3.frac (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68c16e379dbe0bbd
  have hBridge21 : q11EdgeS004G029082P05AtanShifted.hi = N3.frac (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f36ed968e8debaab
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P05AtanSeries.lo) = q11EdgeS004G029082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P05AtanSeries.hi) = q11EdgeS004G029082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_733abd533943fbde : q11EdgeS004G029082P05AtanPositive.lo = N3.frac (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e435772ff8c6ff32 : q11EdgeS004G029082P05AtanPositive.hi = N3.frac (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P05AtanPositive_exact : atanP q11EdgeS004G029082P05AtanMagnitude = q11EdgeS004G029082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P05AtanMagnitude q11EdgeS004G029082P05AtanReduced q11EdgeS004G029082P05AtanShifted q11EdgeS004G029082P05AtanPositive
    q11EdgeS004G029082P05AtanReduced_exact q11EdgeS004G029082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P05AtanMagnitude = N3.frac (199921695030768858773) (177364331456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt7 : (1 : Int) * 177364331456250000000 < (199921695030768858773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22557363574518858772 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082P05AtanShifted.lo = N3.frac (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68c16e379dbe0bbd
  have hBridge24 : q11EdgeS004G029082P05AtanShifted.hi = N3.frac (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f36ed968e8debaab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (263990164489812805448700556707348936061369165686507263803103849370721561548376976113273215411641294184426061652040957329833405185130493184828227129974274667009 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P05AtanShifted.hi) = N3.frac (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (263990164489481497576183426819592794102117465473025456039960107656155449955298040977246182961562790877128853152838791559549382113346427242477726635772727250431 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P05AtanShifted.lo) = N3.frac (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082P05AtanPositive.lo = N3.frac (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_733abd533943fbde
  have hBridge46 : q11EdgeS004G029082P05AtanPositive.hi = N3.frac (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e435772ff8c6ff32
  have hInt47 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P05AtanShifted.hi) = q11EdgeS004G029082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P05AtanShifted.lo) = q11EdgeS004G029082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082P05AtanValue_exact : atanI q11EdgeS004G029082P05AtanArgument = q11EdgeS004G029082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P05AtanArgument q11EdgeS004G029082P05AtanMagnitude q11EdgeS004G029082P05AtanPositive q11EdgeS004G029082P05AtanValue
    q11EdgeS004G029082P05AtanMagnitude_exact q11EdgeS004G029082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P05AtanArgument = N3.frac (199921695030768858773) (177364331456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt7 : (0 : Int) * 177364331456250000000 ≤ (199921695030768858773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199921695030768858773 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P05AtanPositive.lo = N3.frac (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_733abd533943fbde
  have hBridge10 : q11EdgeS004G029082P05AtanPositive.hi = N3.frac (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e435772ff8c6ff32
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (929214395138 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 280842948204373135960497291813122713621076895615980112690740095336744680338271678558535269997516096409950029114323449334332474243125362852022661819847153811456 rfl
  have hInt13 : (307438492457249051636034006089256579919256939494901663541191822337961308391835656858623184933911936140623435061364311450272098661577888012150704160481857490431 : Int) * 1099511627776 < ((929214395138 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82939833305578112759439274034823555822920605408022576480145749353165283362483982066223350884722568153211612949612772721401593871996272475977338180152846188543 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P05AtanPositive.lo) = N3.frac (929214395138) 1099511627776 := root129_rdn_cert (929214395138 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((929214395140 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281337026900651855845373806836053658092722610924048249286639896006329538321716599415859926381303589692019166843793849935454385673265692571037758338193239834623 rfl
  have hInt17 : (307438492457580359510370049884562478122108322537623202651555551557647433430769021218099767202494217751044436664977670543371929943681635064779874995259013083649 : Int) * 1099511627776 ≤ (929214395140 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 82445754609299392874562759011892611351274890099954439884245948683580425379039061208898694500935074871142475220142372120279682441855942756962241661806760165376 rfl
  have hBridge18 : (rup q11EdgeS004G029082P05AtanPositive.hi) = N3.frac (929214395140) 1099511627776 := root129_rup_cert (929214395140 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P05AtanValue.lo = N3.frac (464607197569) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G029082P05AtanValue.hi = N3.frac (232303598785) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (929214395138 : Int) * 549755813888 = (464607197569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P05AtanPositive.lo) = q11EdgeS004G029082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (929214395140 : Int) * 274877906944 = (232303598785 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P05AtanPositive.hi) = q11EdgeS004G029082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P05 : EV := ⟨⟨((75453315495 : Rat) / 1099511627776), ((75453315499 : Rat) / 1099511627776)⟩, ⟨((174301063767 : Rat) / 549755813888), ((348602127535 : Rat) / 1099511627776)⟩, ⟨((464607197569 : Rat) / 549755813888), ((232303598785 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G029082P05AtU_exact : edge q11EdgeS004G029082P05U q11EdgeS004G029082Y = q11EdgeS004G029082P05 := by
  refine q11Edge082_exact q11EdgeS004G029082P05U q11EdgeS004G029082Y q11EdgeS004G029082P05LogArgument q11EdgeS004G029082P05AtanArgument q11EdgeS004G029082P05LogValue q11EdgeS004G029082P05AtanValue q11EdgeS004G029082P05
    q11EdgeS004G029082P05LogArgument_exact q11EdgeS004G029082P05AtanArgument_exact q11EdgeS004G029082P05LogValue_exact q11EdgeS004G029082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P05U = N3.frac (199921695030768858773) (194642074687115822500) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (194642074687115822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194642074687115822499 rfl
  have hInt18 : (0 : Int) * 194642074687115822500 ≤ (199921695030768858773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199921695030768858773 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P05LogValue.lo = N3.frac (174301063767) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G029082P05LogValue.hi = N3.frac (348602127535) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (174301063767 : Int) * (549755813888 : Int) = (174301063767 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) = N3.frac (174301063767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (348602127535 : Int) * (1099511627776 : Int) = (348602127535 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) = N3.frac (348602127535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P05AtanValue.lo = N3.frac (464607197569) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G029082P05AtanValue.hi = N3.frac (232303598785) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((174301063767 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-375454750121 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) - (1 : Rat)) = N3.frac (-375454750121) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (107005612186464241945810042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199921695030768858773 : Int) * (-375454750121 : Int) * (107005612186464241945810042880000 : Int) = (-75061550051544089277125053661533 : Int) * 194642074687115822500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75061550051544089277125053661533) (107005612186464241945810042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (464607197569 : Int) * (1337570152330803024322625536 : Int) = (1030059312332344315373203125 : Int) * 77856829874846329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.lo) = N3.frac (1030059312332344315373203125) (1337570152330803024322625536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (107005612186464241945810042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (107005612186464241945810042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75061550051544089277125053661533 : Int) * 1337570152330803024322625536 + (1030059312332344315373203125 : Int) * 107005612186464241945810042880000) * (107005612186464241945810042880000 : Int) = (7343194935043455952731196338467 : Int) * 107005612186464241945810042880000 * 1337570152330803024322625536 := rfl
  have hBridge57 : ((q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.lo)) = N3.frac (7343194935043455952731196338467) (107005612186464241945810042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((348602127535 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-750909500241 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) - (1 : Rat)) = N3.frac (-750909500241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199921695030768858773 : Int) * (-750909500241 : Int) * (214011224372928483891620085760000 : Int) = (-150123100102888256859219338464293 : Int) * 194642074687115822500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) - (1 : Rat))) = N3.frac (-150123100102888256859219338464293) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (668785076165401512161312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (232303598785 : Int) * (668785076165401512161312768 : Int) = (515029656167280684758203125 : Int) * 77856829874846329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.hi) = N3.frac (515029656167280684758203125) (668785076165401512161312768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (668785076165401512161312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150123100102888256859219338464293 : Int) * 668785076165401512161312768 + (515029656167280684758203125 : Int) * 214011224372928483891620085760000) * (214011224372928483891620085760000 : Int) = (14686389870641562263405661535707 : Int) * 214011224372928483891620085760000 * 668785076165401512161312768 := rfl
  have hBridge77 : ((q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.hi)) = N3.frac (14686389870641562263405661535707) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (107005612186464241945810042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (75453315495 : Int) * 107005612186464241945810042880000 ≤ (7343194935043455952731196338467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65205623810816740319583788859392 rfl
  have hInt80 : (7343194935043455952731196338467 : Int) * 1099511627776 < ((75453315495 : Int)+1) * 107005612186464241945810042880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41799988375647501626226254020607 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.lo))) = N3.frac (75453315495) 1099511627776 := root129_rdn_cert (75453315495 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (214011224372928483891620085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((75453315499 : Int)-1) * 214011224372928483891620085760000 < (14686389870641562263405661535707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98222092411592623336218408517631 rfl
  have hInt84 : (14686389870641562263405661535707 : Int) * 1099511627776 ≤ (75453315499 : Int) * 214011224372928483891620085760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115789131961335860555401677242368 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.hi))) = N3.frac (75453315499) 1099511627776 := root129_rup_cert (75453315499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P05.g.lo = N3.frac (75453315495) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (75453315495 : Int) * 1099511627776 = (75453315495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.lo))) = q11EdgeS004G029082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P05.g.hi = N3.frac (75453315499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (75453315499 : Int) * 1099511627776 = (75453315499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P05AtanValue.hi))) = q11EdgeS004G029082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P05.l.lo = N3.frac (174301063767) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (174301063767 : Int) * 549755813888 = (174301063767 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.lo) = q11EdgeS004G029082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P05.l.hi = N3.frac (348602127535) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (348602127535 : Int) * 1099511627776 = (348602127535 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P05LogValue.hi) = q11EdgeS004G029082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P05.a.lo = N3.frac (464607197569) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (464607197569 : Int) * 549755813888 = (464607197569 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G029082P05AtanValue.lo = q11EdgeS004G029082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P05.a.hi = N3.frac (232303598785) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (232303598785 : Int) * 274877906944 = (232303598785 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G029082P05AtanValue.hi = q11EdgeS004G029082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P05_exact : edge (q11EdgeS004G029082X - pinnedEdge 5) q11EdgeS004G029082Y = q11EdgeS004G029082P05 := by
  rw [q11EdgeS004G029082P05U_exact]
  exact q11EdgeS004G029082P05AtU_exact

end Li2Lean.P0.Q11Data
end
