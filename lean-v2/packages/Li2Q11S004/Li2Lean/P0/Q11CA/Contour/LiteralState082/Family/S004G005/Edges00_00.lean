/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082P00U : Rat := ((424702264046573386959 : Rat) / 216436121822655205000)
def q11EdgeS004G005082P00LogArgument : Rat := ((197610546376322573877539830724832751267681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082P00AtanArgument : Rat := ((424702264046573386959 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082P00U_exact : q11EdgeS004G005082X - pinnedEdge 0 = q11EdgeS004G005082P00U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (8 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (424702264046573386959 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 0) = N3.frac (424702264046573386959) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P00U = N3.frac (424702264046573386959) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (424702264046573386959 : Int) * 216436121822655205000 = (424702264046573386959 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 0) = q11EdgeS004G005082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P00LogArgument_exact : q11EdgeS004G005082P00U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P00LogArgument := by
  have hBridge1 : q11EdgeS004G005082P00U = N3.frac (424702264046573386959) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (424702264046573386959 : Int) * (424702264046573386959 : Int) * (46844594829631244658081196313592025000000 : Int) = (180372013086285341769439830724832751267681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082P00U * q11EdgeS004G005082P00U) = N3.frac (180372013086285341769439830724832751267681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00U ^ 2) = (q11EdgeS004G005082P00U * q11EdgeS004G005082P00U) := pow_two q11EdgeS004G005082P00U
  have hBridge8 : (q11EdgeS004G005082P00U ^ 2) = N3.frac (180372013086285341769439830724832751267681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((180372013086285341769439830724832751267681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (197610546376322573877539830724832751267681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P00U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (197610546376322573877539830724832751267681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P00LogArgument = N3.frac (197610546376322573877539830724832751267681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197610546376322573877539830724832751267681 : Int) * 46844594829631244658081196313592025000000 = (197610546376322573877539830724832751267681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P00U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P00AtanArgument_exact : q11EdgeS004G005082P00U / q11EdgeS004G005082Y = q11EdgeS004G005082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P00U = N3.frac (424702264046573386959) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (424702264046573386959 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (424702264046573386959 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P00U / q11EdgeS004G005082Y) = N3.frac (424702264046573386959) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P00AtanArgument = N3.frac (424702264046573386959) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (424702264046573386959 : Int) * 131295595090000000000 = (424702264046573386959 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P00U / q11EdgeS004G005082Y) = q11EdgeS004G005082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P00LogK : Int := 2
def q11EdgeS004G005082P00LogDown : Rat := ((579776317583 : Rat) / 549755813888)
def q11EdgeS004G005082P00LogUp : Rat := ((1159552635167 : Rat) / 1099511627776)
def q11EdgeS004G005082P00LogY : Rat := ((30020503695 : Rat) / 1129532131471)
theorem q11EdgeS004G005082P00LogK_exact : logRed q11EdgeS004G005082P00LogArgument = q11EdgeS004G005082P00LogK := by
  have hBridge1 : q11EdgeS004G005082P00LogArgument = N3.frac (197610546376322573877539830724832751267681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12448409794792218841553032104788716442721 : Int) * 197610546376322573877539830724832751267681 + (-52512719343859896125097910543689901861823 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P00LogArgument.num = (197610546376322573877539830724832751267681 : Int) ∧ q11EdgeS004G005082P00LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (12448409794792218841553032104788716442721) (-52512719343859896125097910543689901861823) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 197610546376322573877539830724832751267681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (197610546376322573877539830724832751267681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 197610546376322573877539830724832751267681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197610546376322573877539830724832751267681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (197610546376322573877539830724832751267681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P00LogArgument / pow2z (2 : Int)) = N3.frac (197610546376322573877539830724832751267681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (187378379318524978632324785254368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187378379318524978632324785254368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (197610546376322573877539830724832751267681 : Int) * 3 ≤ (4 : Int) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156681878145132192896679648842974146196957 rfl
  have hBridge42 : (q11EdgeS004G005082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (187378379318524978632324785254368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187378379318524978632324785254368099999999 rfl
  have hInt45 : (2 : Int) * 187378379318524978632324785254368100000000 ≤ (197610546376322573877539830724832751267681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218074880491917764367969921665762053803043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 197610546376322573877539830724832751267681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G005082P00LogDown_exact : rdn (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK) = q11EdgeS004G005082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogArgument = N3.frac (197610546376322573877539830724832751267681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197610546376322573877539830724832751267681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (197610546376322573877539830724832751267681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK) = N3.frac (197610546376322573877539830724832751267681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187378379318524978632324785254368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159552635166 : Int) * 187378379318524978632324785254368100000000 ≤ (197610546376322573877539830724832751267681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217215641787996058766324515859210707456 rfl
  have hInt18 : (197610546376322573877539830724832751267681 : Int) * 1099511627776 < ((1159552635166 : Int)+1) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182161163676736982573558460738508889292543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK)) = N3.frac (1159552635166) 1099511627776 := root129_rdn_cert (1159552635166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P00LogDown = N3.frac (579776317583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159552635166 : Int) * 549755813888 = (579776317583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK)) = q11EdgeS004G005082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P00LogUp_exact : rup (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK) = q11EdgeS004G005082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogArgument = N3.frac (197610546376322573877539830724832751267681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197610546376322573877539830724832751267681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (197610546376322573877539830724832751267681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK) = N3.frac (197610546376322573877539830724832751267681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187378379318524978632324785254368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159552635167 : Int)-1) * 187378379318524978632324785254368100000000 < (197610546376322573877539830724832751267681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5217215641787996058766324515859210707455 rfl
  have hInt18 : (197610546376322573877539830724832751267681 : Int) * 1099511627776 ≤ (1159552635167 : Int) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182161163676736982573558460738508889292544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK)) = N3.frac (1159552635167) 1099511627776 := root129_rup_cert (1159552635167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P00LogUp = N3.frac (1159552635167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159552635167 : Int) * 1099511627776 = (1159552635167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P00LogArgument / pow2z q11EdgeS004G005082P00LogK)) = q11EdgeS004G005082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P00LogY_exact : logCoordinate q11EdgeS004G005082P00LogDown = q11EdgeS004G005082P00LogY := by
  have hBridge1 : q11EdgeS004G005082P00LogDown = N3.frac (579776317583) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579776317583 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30020503695 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P00LogDown - (1 : Rat)) = N3.frac (30020503695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579776317583 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129532131471 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P00LogDown + (1 : Rat)) = N3.frac (1129532131471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30020503695 : Int) * 549755813888 * (1129532131471 : Int) = (30020503695 : Int) * 549755813888 * (1129532131471 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P00LogDown - (1 : Rat)) / (q11EdgeS004G005082P00LogDown + (1 : Rat))) = N3.frac (30020503695) (1129532131471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P00LogDown = ((q11EdgeS004G005082P00LogDown - (1 : Rat)) / (q11EdgeS004G005082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P00LogDown = N3.frac (30020503695) (1129532131471) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt23 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30020503695 : Int) * 1129532131471 = (30020503695 : Int) * 1129532131471 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P00LogDown = q11EdgeS004G005082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P00LogH0 : Rat := ((37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636 : Rat) / 37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211)
def q11EdgeS004G005082P00LogH1 : Rat := ((29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211 : Rat) / 87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713)
def q11EdgeS004G005082P00LogH2 : Rat := ((22856167755961659700563883980613876163261100434112974420922049656783594656 : Rat) / 114223174929339510271026184266706932034301112958846387959321067447570677655)
def q11EdgeS004G005082P00LogH3 : Rat := ((17915367473093685691020190830747944156032479548791 : Rat) / 125338670552278863641207396573313028202454666682637)
def q11EdgeS004G005082P00LogH4 : Rat := ((14042382272058538292739476 : Rat) / 126308440766516622433760259)
def q11EdgeS004G005082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P00LogP1 : Rat := ((901230642101508653025 : Rat) / 1275842836025420428623841)
def q11EdgeS004G005082P00LogP2 : Rat := ((812216670262697581078855990738949841650625 : Rat) / 1627774942237387839496199955497571794837073593281)
def q11EdgeS004G005082P00LogP3 : Rat := ((731994551266400269810361441517450218124453781280241986399390625 : Rat) / 2076784998715263823109566986667398764260020235615388871987655771774012321)
def q11EdgeS004G005082P00LogP4 : Rat := ((659695919452623609110856859519763476400175200876825812469703405462983762024562890625 : Rat) / 2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961)
def q11EdgeS004G005082P00LogP5 : Rat := ((594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625 : Rat) / 3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201)
def q11EdgeS004G005082P00LogP6 : Rat := ((535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625 : Rat) / 4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041)
theorem q11EdgeS004G005082P00LogH6_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 6 0 = q11EdgeS004G005082P00LogH6 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P00LogH5_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 5 1 = q11EdgeS004G005082P00LogH5 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901230642101508653025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1275842836025420428623841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH6)) = q11EdgeS004G005082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 5 0 q11EdgeS004G005082P00LogH6 q11EdgeS004G005082P00LogH5 q11EdgeS004G005082P00LogH6_exact hBridge32
theorem q11EdgeS004G005082P00LogH4_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 4 2 = q11EdgeS004G005082P00LogH4 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH4 = N3.frac (14042382272058538292739476) (126308440766516622433760259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14034271196279624714862251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901230642101508653025 : Int) * (1 : Int) * (14034271196279624714862251 : Int) = (901230642101508653025 : Int) * 1275842836025420428623841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH5) = N3.frac (901230642101508653025) (14034271196279624714862251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14034271196279624714862251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126308440766516622433760259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14034271196279624714862251 + (901230642101508653025 : Int) * 9) * (126308440766516622433760259 : Int) = (14042382272058538292739476 : Int) * 9 * 14034271196279624714862251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH5)) = N3.frac (14042382272058538292739476) (126308440766516622433760259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126308440766516622433760259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126308440766516622433760259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14042382272058538292739476 : Int) * 126308440766516622433760259 = (14042382272058538292739476 : Int) * 126308440766516622433760259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH5)) = q11EdgeS004G005082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 4 1 q11EdgeS004G005082P00LogH5 q11EdgeS004G005082P00LogH4 q11EdgeS004G005082P00LogH5_exact hBridge32
theorem q11EdgeS004G005082P00LogH3_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 3 3 = q11EdgeS004G005082P00LogH3 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH3 = N3.frac (17915367473093685691020190830747944156032479548791) (125338670552278863641207396573313028202454666682637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P00LogH4 = N3.frac (14042382272058538292739476) (126308440766516622433760259) := rfl
  have hInt19 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126308440766516622433760259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17905524364611266234458199510473289743207809526091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901230642101508653025 : Int) * (14042382272058538292739476 : Int) * (17905524364611266234458199510473289743207809526091 : Int) = (1406158354631350937427331467807773260667146100 : Int) * 1275842836025420428623841 * 126308440766516622433760259 := rfl
  have hBridge23 : ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH4) = N3.frac (1406158354631350937427331467807773260667146100) (17905524364611266234458199510473289743207809526091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17905524364611266234458199510473289743207809526091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125338670552278863641207396573313028202454666682637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17905524364611266234458199510473289743207809526091 + (1406158354631350937427331467807773260667146100 : Int) * 7) * (125338670552278863641207396573313028202454666682637 : Int) = (17915367473093685691020190830747944156032479548791 : Int) * 7 * 17905524364611266234458199510473289743207809526091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH4)) = N3.frac (17915367473093685691020190830747944156032479548791) (125338670552278863641207396573313028202454666682637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125338670552278863641207396573313028202454666682637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125338670552278863641207396573313028202454666682637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17915367473093685691020190830747944156032479548791 : Int) * 125338670552278863641207396573313028202454666682637 = (17915367473093685691020190830747944156032479548791 : Int) * 125338670552278863641207396573313028202454666682637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH4)) = q11EdgeS004G005082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 3 2 q11EdgeS004G005082P00LogH4 q11EdgeS004G005082P00LogH3 q11EdgeS004G005082P00LogH4_exact hBridge32
theorem q11EdgeS004G005082P00LogH2_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 2 4 = q11EdgeS004G005082P00LogH2 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH2 = N3.frac (22856167755961659700563883980613876163261100434112974420922049656783594656) (114223174929339510271026184266706932034301112958846387959321067447570677655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P00LogH3 = N3.frac (17915367473093685691020190830747944156032479548791) (125338670552278863641207396573313028202454666682637) := rfl
  have hInt19 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125338670552278863641207396573313028202454666682637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22844634985867902054205236853341386406860222591769277591864213489514135531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901230642101508653025 : Int) * (17915367473093685691020190830747944156032479548791 : Int) * (22844634985867902054205236853341386406860222591769277591864213489514135531 : Int) = (2306554018751529271729425454497951280175568468739365811567233453891825 : Int) * 1275842836025420428623841 * 125338670552278863641207396573313028202454666682637 := rfl
  have hBridge23 : ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH3) = N3.frac (2306554018751529271729425454497951280175568468739365811567233453891825) (22844634985867902054205236853341386406860222591769277591864213489514135531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22844634985867902054205236853341386406860222591769277591864213489514135531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114223174929339510271026184266706932034301112958846387959321067447570677655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22844634985867902054205236853341386406860222591769277591864213489514135531 + (2306554018751529271729425454497951280175568468739365811567233453891825 : Int) * 5) * (114223174929339510271026184266706932034301112958846387959321067447570677655 : Int) = (22856167755961659700563883980613876163261100434112974420922049656783594656 : Int) * 5 * 22844634985867902054205236853341386406860222591769277591864213489514135531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH3)) = N3.frac (22856167755961659700563883980613876163261100434112974420922049656783594656) (114223174929339510271026184266706932034301112958846387959321067447570677655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114223174929339510271026184266706932034301112958846387959321067447570677655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114223174929339510271026184266706932034301112958846387959321067447570677655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22856167755961659700563883980613876163261100434112974420922049656783594656 : Int) * 114223174929339510271026184266706932034301112958846387959321067447570677655 = (22856167755961659700563883980613876163261100434112974420922049656783594656 : Int) * 114223174929339510271026184266706932034301112958846387959321067447570677655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH3)) = q11EdgeS004G005082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 2 3 q11EdgeS004G005082P00LogH3 q11EdgeS004G005082P00LogH2 q11EdgeS004G005082P00LogH3_exact hBridge32
theorem q11EdgeS004G005082P00LogH1_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 1 5 = q11EdgeS004G005082P00LogH1 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH1 = N3.frac (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211) (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P00LogH2 = N3.frac (22856167755961659700563883980613876163261100434112974420922049656783594656) (114223174929339510271026184266706932034301112958846387959321067447570677655) := rfl
  have hInt19 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114223174929339510271026184266706932034301112958846387959321067447570677655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29146163888335244491303391068917584715551156683475298212375421100879106464932391560760015091794571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901230642101508653025 : Int) * (22856167755961659700563883980613876163261100434112974420922049656783594656 : Int) * (29146163888335244491303391068917584715551156683475298212375421100879106464932391560760015091794571 : Int) = (4119735748537024940309164382321964772911757627963780786868641567656607061215383079889629646880 : Int) * 1275842836025420428623841 * 114223174929339510271026184266706932034301112958846387959321067447570677655 := rfl
  have hBridge23 : ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH2) = N3.frac (4119735748537024940309164382321964772911757627963780786868641567656607061215383079889629646880) (29146163888335244491303391068917584715551156683475298212375421100879106464932391560760015091794571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29146163888335244491303391068917584715551156683475298212375421100879106464932391560760015091794571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29146163888335244491303391068917584715551156683475298212375421100879106464932391560760015091794571 + (4119735748537024940309164382321964772911757627963780786868641567656607061215383079889629646880 : Int) * 3) * (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 : Int) = (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211 : Int) * 3 * 29146163888335244491303391068917584715551156683475298212375421100879106464932391560760015091794571 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH2)) = N3.frac (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211) (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211 : Int) * 87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 = (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211 : Int) * 87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH2)) = q11EdgeS004G005082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 1 4 q11EdgeS004G005082P00LogH2 q11EdgeS004G005082P00LogH1 q11EdgeS004G005082P00LogH2_exact hBridge32
theorem q11EdgeS004G005082P00LogH0_exact : hsum (q11EdgeS004G005082P00LogY ^ 2) 0 6 = q11EdgeS004G005082P00LogH0 := by
  have hBridge1 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt2 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge6 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge8 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P00LogH0 = N3.frac (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636) (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P00LogH1 = N3.frac (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211) (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713) := rfl
  have hInt19 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (901230642101508653025 : Int) * (29158523095580855566124318562064550609869891956359189554736027025582076286116037709999683980735211 : Int) * (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) = (8759518164054001409466086349332101729501903886603354462668915730525529549278722044088552836849094445198521105933054425 : Int) * 1275842836025420428623841 * 87438491665005733473910173206752754146653470050425894637126263302637319394797174682280045275383713 := rfl
  have hBridge23 : ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH1) = N3.frac (8759518164054001409466086349332101729501903886603354462668915730525529549278722044088552836849094445198521105933054425) (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 + (8759518164054001409466086349332101729501903886603354462668915730525529549278722044088552836849094445198521105933054425 : Int) * 1) * (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) = (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636 : Int) * 1 * 37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH1)) = N3.frac (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636) (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636 : Int) * 37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 = (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636 : Int) * 37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P00LogY ^ 2) * q11EdgeS004G005082P00LogH1)) = q11EdgeS004G005082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 0 5 q11EdgeS004G005082P00LogH1 q11EdgeS004G005082P00LogH0 q11EdgeS004G005082P00LogH1_exact hBridge32
theorem q11EdgeS004G005082P00LogP0_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P00LogP0 := by
  have hBridge1 : q11EdgeS004G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P00LogP1_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P00LogP1 := by
  have hBridge1 : q11EdgeS004G005082P00LogP1 = N3.frac (901230642101508653025) (1275842836025420428623841) := rfl
  have hBridge2 : q11EdgeS004G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt4 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge8 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge10 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (901230642101508653025 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1 * 1275842836025420428623841 := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogP0 * (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901230642101508653025 : Int) * 1275842836025420428623841 = (901230642101508653025 : Int) * 1275842836025420428623841 := rfl
  have hBridge19 : (q11EdgeS004G005082P00LogP0 * (q11EdgeS004G005082P00LogY ^ 2)) = q11EdgeS004G005082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 0 q11EdgeS004G005082P00LogP0 q11EdgeS004G005082P00LogP1 q11EdgeS004G005082P00LogP0_exact hBridge19
theorem q11EdgeS004G005082P00LogP2_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P00LogP2 := by
  have hBridge1 : q11EdgeS004G005082P00LogP2 = N3.frac (812216670262697581078855990738949841650625) (1627774942237387839496199955497571794837073593281) := rfl
  have hBridge2 : q11EdgeS004G005082P00LogP1 = N3.frac (901230642101508653025) (1275842836025420428623841) := rfl
  have hBridge3 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt4 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge8 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge10 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge9.trans hBridge8
  have hInt11 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1627774942237387839496199955497571794837073593281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (901230642101508653025 : Int) * (901230642101508653025 : Int) * (1627774942237387839496199955497571794837073593281 : Int) = (812216670262697581078855990738949841650625 : Int) * 1275842836025420428623841 * 1275842836025420428623841 := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogP1 * (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (812216670262697581078855990738949841650625) (1627774942237387839496199955497571794837073593281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1627774942237387839496199955497571794837073593281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1627774942237387839496199955497571794837073593281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812216670262697581078855990738949841650625 : Int) * 1627774942237387839496199955497571794837073593281 = (812216670262697581078855990738949841650625 : Int) * 1627774942237387839496199955497571794837073593281 := rfl
  have hBridge19 : (q11EdgeS004G005082P00LogP1 * (q11EdgeS004G005082P00LogY ^ 2)) = q11EdgeS004G005082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 1 q11EdgeS004G005082P00LogP1 q11EdgeS004G005082P00LogP2 q11EdgeS004G005082P00LogP1_exact hBridge19
theorem q11EdgeS004G005082P00LogP3_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P00LogP3 := by
  have hBridge1 : q11EdgeS004G005082P00LogP3 = N3.frac (731994551266400269810361441517450218124453781280241986399390625) (2076784998715263823109566986667398764260020235615388871987655771774012321) := rfl
  have hBridge2 : q11EdgeS004G005082P00LogP2 = N3.frac (812216670262697581078855990738949841650625) (1627774942237387839496199955497571794837073593281) := rfl
  have hBridge3 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt4 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge8 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge10 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge9.trans hBridge8
  have hInt11 : (1627774942237387839496199955497571794837073593281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2076784998715263823109566986667398764260020235615388871987655771774012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812216670262697581078855990738949841650625 : Int) * (901230642101508653025 : Int) * (2076784998715263823109566986667398764260020235615388871987655771774012321 : Int) = (731994551266400269810361441517450218124453781280241986399390625 : Int) * 1627774942237387839496199955497571794837073593281 * 1275842836025420428623841 := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogP2 * (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (731994551266400269810361441517450218124453781280241986399390625) (2076784998715263823109566986667398764260020235615388871987655771774012321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2076784998715263823109566986667398764260020235615388871987655771774012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2076784998715263823109566986667398764260020235615388871987655771774012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731994551266400269810361441517450218124453781280241986399390625 : Int) * 2076784998715263823109566986667398764260020235615388871987655771774012321 = (731994551266400269810361441517450218124453781280241986399390625 : Int) * 2076784998715263823109566986667398764260020235615388871987655771774012321 := rfl
  have hBridge19 : (q11EdgeS004G005082P00LogP2 * (q11EdgeS004G005082P00LogY ^ 2)) = q11EdgeS004G005082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 2 q11EdgeS004G005082P00LogP2 q11EdgeS004G005082P00LogP3 q11EdgeS004G005082P00LogP2_exact hBridge19
theorem q11EdgeS004G005082P00LogP4_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P00LogP4 := by
  have hBridge1 : q11EdgeS004G005082P00LogP4 = N3.frac (659695919452623609110856859519763476400175200876825812469703405462983762024562890625) (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961) := rfl
  have hBridge2 : q11EdgeS004G005082P00LogP3 = N3.frac (731994551266400269810361441517450218124453781280241986399390625) (2076784998715263823109566986667398764260020235615388871987655771774012321) := rfl
  have hBridge3 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt4 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge8 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge10 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge9.trans hBridge8
  have hInt11 : (2076784998715263823109566986667398764260020235615388871987655771774012321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731994551266400269810361441517450218124453781280241986399390625 : Int) * (901230642101508653025 : Int) * (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 : Int) = (659695919452623609110856859519763476400175200876825812469703405462983762024562890625 : Int) * 2076784998715263823109566986667398764260020235615388871987655771774012321 * 1275842836025420428623841 := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogP3 * (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (659695919452623609110856859519763476400175200876825812469703405462983762024562890625) (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (659695919452623609110856859519763476400175200876825812469703405462983762024562890625 : Int) * 2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 = (659695919452623609110856859519763476400175200876825812469703405462983762024562890625 : Int) * 2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 := rfl
  have hBridge19 : (q11EdgeS004G005082P00LogP3 * (q11EdgeS004G005082P00LogY ^ 2)) = q11EdgeS004G005082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 3 q11EdgeS004G005082P00LogP3 q11EdgeS004G005082P00LogP4 q11EdgeS004G005082P00LogP3_exact hBridge19
theorem q11EdgeS004G005082P00LogP5_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P00LogP5 := by
  have hBridge1 : q11EdgeS004G005082P00LogP5 = N3.frac (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625) (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201) := rfl
  have hBridge2 : q11EdgeS004G005082P00LogP4 = N3.frac (659695919452623609110856859519763476400175200876825812469703405462983762024562890625) (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961) := rfl
  have hBridge3 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt4 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge8 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge10 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge9.trans hBridge8
  have hInt11 : (2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659695919452623609110856859519763476400175200876825812469703405462983762024562890625 : Int) * (901230642101508653025 : Int) * (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 : Int) = (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625 : Int) * 2649651262575931317391217369901598610504650607588663473852311009170827860448399232796365008344961 * 1275842836025420428623841 := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogP4 * (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625) (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625 : Int) * 3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 = (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625 : Int) * 3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 := rfl
  have hBridge19 : (q11EdgeS004G005082P00LogP4 * (q11EdgeS004G005082P00LogY ^ 2)) = q11EdgeS004G005082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 4 q11EdgeS004G005082P00LogP4 q11EdgeS004G005082P00LogP5 q11EdgeS004G005082P00LogP4_exact hBridge19
theorem q11EdgeS004G005082P00LogP6_exact : (q11EdgeS004G005082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P00LogP6 := by
  have hBridge1 : q11EdgeS004G005082P00LogP6 = N3.frac (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625) (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041) := rfl
  have hBridge2 : q11EdgeS004G005082P00LogP5 = N3.frac (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625) (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201) := rfl
  have hBridge3 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hInt4 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge8 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge10 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge9.trans hBridge8
  have hInt11 : (3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594538177080033108013059294538257447237714584054673850409257792816342004394774941867905057241744150390625 : Int) * (901230642101508653025 : Int) * (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 : Int) = (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625 : Int) * 3380538581323212148120008540591036770116500212195060221140539936236542990776031830430199546440543769692665623434236815201 * 1275842836025420428623841 := rfl
  have hBridge15 : (q11EdgeS004G005082P00LogP5 * (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625) (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625 : Int) * 4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 = (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625 : Int) * 4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 := rfl
  have hBridge19 : (q11EdgeS004G005082P00LogP5 * (q11EdgeS004G005082P00LogY ^ 2)) = q11EdgeS004G005082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00LogY ^ 2) 5 q11EdgeS004G005082P00LogP5 q11EdgeS004G005082P00LogP6 q11EdgeS004G005082P00LogP5_exact hBridge19
def q11EdgeS004G005082P00LogPositive : QI := ⟨((395676446283 : Rat) / 274877906944), ((791352892567 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082P00LogPositive_exact : logPos q11EdgeS004G005082P00LogArgument q11EdgeS004G005082P00LogK = q11EdgeS004G005082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P00LogArgument q11EdgeS004G005082P00LogK q11EdgeS004G005082P00LogDown q11EdgeS004G005082P00LogUp q11EdgeS004G005082P00LogY q11EdgeS004G005082P00LogH0 q11EdgeS004G005082P00LogP6 q11EdgeS004G005082P00LogPositive
    q11EdgeS004G005082P00LogDown_exact q11EdgeS004G005082P00LogUp_exact q11EdgeS004G005082P00LogY_exact q11EdgeS004G005082P00LogH0_exact q11EdgeS004G005082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P00LogDown = N3.frac (579776317583) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G005082P00LogUp = N3.frac (1159552635167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P00LogY = N3.frac (30020503695) (1129532131471) := rfl
  have hBridge7 : q11EdgeS004G005082P00LogH0 = N3.frac (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636) (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211) := rfl
  have hBridge8 : q11EdgeS004G005082P00LogP6 = N3.frac (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625) (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579776317583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579776317582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129532131471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129532131470 rfl
  have hInt15 : (0 : Int) * 1129532131471 ≤ (30020503695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30020503695 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G005082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30020503695 : Int) * (37194683912719387630729560032850736573011004238032265787008608214332498428085628856776283563682830561064520378882538021636 : Int) * (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) = (1116603145836149433866454052511919858673548490003508294588114005895176121018926312871251046511908182666496357167646032649501527945020 : Int) * 1129532131471 * 37185924394555333629320093946501404471281502334145662432545939298601972898536350134732195010845981466619321857776604967211 := rfl
  have hBridge21 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0) = N3.frac (1116603145836149433866454052511919858673548490003508294588114005895176121018926312871251046511908182666496357167646032649501527945020) (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1116603145836149433866454052511919858673548490003508294588114005895176121018926312871251046511908182666496357167646032649501527945020 : Int) * (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) = (2233206291672298867732908105023839717347096980007016589176228011790352242037852625742502093023816365332992714335292065299003055890040 : Int) * 1 * 42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) = N3.frac (2233206291672298867732908105023839717347096980007016589176228011790352242037852625742502093023816365332992714335292065299003055890040) (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4871712668127787877089988161728401684495501072820518397916522207785973306834842934165020869471653905921234831802953346159924548327827427826549689402703487311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30020503695 : Int) * (535816023083698692843197860817590835833361894000132091711735448874108996251041240378966988630057549695482490039075371337890625 : Int) * (4871712668127787877089988161728401684495501072820518397916522207785973306834842934165020869471653905921234831802953346159924548327827427826549689402703487311 : Int) = (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * 1129532131471 * 4313035930888758359403751193023153471126529456752499432693070486002435912934375497790004886556486638230151971831381012239079094920604055059807041 := rfl
  have hBridge31 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) = N3.frac (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375) (4871712668127787877089988161728401684495501072820518397916522207785973306834842934165020869471653905921234831802953346159924548327827427826549689402703487311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129532131471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30020503695 : Int) * (30020503695 : Int) * (1275842836025420428623841 : Int) = (901230642101508653025 : Int) * 1129532131471 * 1129532131471 := rfl
  have hBridge36 : (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) = N3.frac (901230642101508653025) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G005082P00LogY ^ 2) = (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogY) := pow_two q11EdgeS004G005082P00LogY
  have hBridge38 : (q11EdgeS004G005082P00LogY ^ 2) = N3.frac (901230642101508653025) (1275842836025420428623841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1275842836025420428623841 - (901230642101508653025 : Int) * 1) * (1275842836025420428623841 : Int) = (1274941605383318919970816 : Int) * 1 * 1275842836025420428623841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2)) = N3.frac (1274941605383318919970816) (1275842836025420428623841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4871712668127787877089988161728401684495501072820518397916522207785973306834842934165020869471653905921234831802953346159924548327827427826549689402703487311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1275842836025420428623841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4868271384756468793005668327825987743885477875822404895161090558083342872716874263249390257529519921015732403378398267404008180115062159034431779935445057536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1274941605383318919970816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * 1275842836025420428623841 * (4868271384756468793005668327825987743885477875822404895161090558083342872716874263249390257529519921015732403378398267404008180115062159034431779935445057536 : Int) = (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * 4871712668127787877089988161728401684495501072820518397916522207785973306834842934165020869471653905921234831802953346159924548327827427826549689402703487311 * (1274941605383318919970816 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))) = N3.frac (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375) (4868271384756468793005668327825987743885477875822404895161090558083342872716874263249390257529519921015732403378398267404008180115062159034431779935445057536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4868271384756468793005668327825987743885477875822404895161090558083342872716874263249390257529519921015732403378398267404008180115062159034431779935445057536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * (2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 : Int) = (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * 1 * 4868271384756468793005668327825987743885477875822404895161090558083342872716874263249390257529519921015732403378398267404008180115062159034431779935445057536 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2)))) = N3.frac (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375) (2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G005082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G005082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G005082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159552635167 : Int) * 549755813888 - (579776317583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G005082P00LogUp - q11EdgeS004G005082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159552635166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579776317583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1159552635166 : Int) = (1 : Int) * 1099511627776 * (579776317583 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G005082P00LogUp - q11EdgeS004G005082P00LogDown) / q11EdgeS004G005082P00LogDown) = N3.frac (1) (1159552635166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2233206291672298867732908105023839717347096980007016589176228011790352242037852625742502093023816365332992714335292065299003055890040 : Int) * 2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 - (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * 42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381) * (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) = (1423603807328404537954526501199451591878736089375992295843760270585135823309974611383859881661737202956100088004484140102880526590802741294532764572350583195 : Int) * 42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 * 2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) = N3.frac (1423603807328404537954526501199451591878736089375992295843760270585135823309974611383859881661737202956100088004484140102880526590802741294532764572350583195) (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G005082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1423603807328404537954526501199451591878736089375992295843760270585135823309974611383859881661737202956100088004484140102880526590802741294532764572350583195 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448) * (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 : Int) = (18378409498843709073248149972694796624664652980690586098493123070348996923986081730812715142795230788468947437970758528056664294481610768467923549515381220975502404491227991 : Int) * 26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogK : Rat) * L2.lo)) = N3.frac (18378409498843709073248149972694796624664652980690586098493123070348996923986081730812715142795230788468947437970758528056664294481610768467923549515381220975502404491227991) (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2233206291672298867732908105023839717347096980007016589176228011790352242037852625742502093023816365332992714335292065299003055890040 : Int) * 2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 + (16085466900824381902765891436290581408133579143103163789720232917787672711787124704394161682451665658695878217025862879632642601318359375 : Int) * 42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381) * (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) = (1423603807328404538308406773017587993739585700974385086822699011733405426683819735575188681321053946452771645018420784594189847365371724646450901801354489445 : Int) * 42002696442101541181577451935921695635741685138342611751222865577075669178529539583856814258367293408885485254566988125571806896197381 * 2434135692378234396502834163912993871942738937911202447580545279041671436358437131624695128764759960507866201689199133702004090057531079517215889967722528768 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) = N3.frac (1423603807328404538308406773017587993739585700974385086822699011733405426683819735575188681321053946452771645018420784594189847365371724646450901801354489445) (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159552635166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1423603807328404538308406773017587993739585700974385086822699011733405426683819735575188681321053946452771645018420784594189847365371724646450901801354489445 : Int) * 1159552635166 + (1 : Int) * 26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448) * (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) = (1423603807351495764876424907659005255020327533982049274518457188132090546128420588879393424730027062201435199520462322511304144791362284892056664125303516773 : Int) * 26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 * 1159552635166 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogUp - q11EdgeS004G005082P00LogDown) / q11EdgeS004G005082P00LogDown)) = N3.frac (1423603807351495764876424907659005255020327533982049274518457188132090546128420588879393424730027062201435199520462322511304144791362284892056664125303516773) (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G005082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1423603807351495764876424907659005255020327533982049274518457188132090546128420588879393424730027062201435199520462322511304144791362284892056664125303516773 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448) * (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 : Int) = (18378409498854719828298546601881367183148088514315303259603732684807558428667296050821207762628307015724329214946773095212309986657343345095162771819829643086717399674834089 : Int) * 26775492616160578361531175803042932591370128317023226923385998069458385799942808447871646416412359565586528218581190470722044990632841874689374789644947816448 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogUp - q11EdgeS004G005082P00LogDown) / q11EdgeS004G005082P00LogDown)) + ((q11EdgeS004G005082P00LogK : Rat) * L2.hi)) = N3.frac (18378409498854719828298546601881367183148088514315303259603732684807558428667296050821207762628307015724329214946773095212309986657343345095162771819829643086717399674834089) (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1582705785132 : Int) * 12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 ≤ (18378409498843709073248149972694796624664652980690586098493123070348996923986081730812715142795230788468947437970758528056664294481610768467923549515381220975502404491227991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8973226731756884514001422064504604287823747929319101575153204708680924908529311430821965182552750159131875322086855768342665544172605883102520722177035381552061497544278016 rfl
  have hInt114 : (18378409498843709073248149972694796624664652980690586098493123070348996923986081730812715142795230788468947437970758528056664294481610768467923549515381220975502404491227991 : Int) * 1099511627776 < ((1582705785132 : Int)+1) * 12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3794323076821882481205017813502775526023855066087634285378601316565879233441708527612924809404132110530279933507965432372420911474310446610048891110388618447938502455721983 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogK : Rat) * L2.lo))) = N3.frac (1582705785132) 1099511627776 := root129_rdn_cert (1582705785132 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1582705785134 : Int)-1) * 12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 < (18378409498854719828298546601881367183148088514315303259603732684807558428667296050821207762628307015724329214946773095212309986657343345095162771819829643086717399674834089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8312130131682528190144647743696833982448092254240386891630143594887921727416978049135459225649582348694895708884095920089531461212138850306361550226361240978802299124056063 rfl
  have hInt118 : (18378409498854719828298546601881367183148088514315303259603732684807558428667296050821207762628307015724329214946773095212309986657343345095162771819829643086717399674834089 : Int) * 1099511627776 ≤ (1582705785134 : Int) * 12767549808578766995206439878007379813847602995406735860531806025246804141971019958434889991956882269662155255594821200715086455646916329712569613287424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4455419676896238805061792134310545831399510741166348968901662430358882414554041909299430766307299920967259546710725280625554994434777479406208063061062759021197700875943936 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogUp - q11EdgeS004G005082P00LogDown) / q11EdgeS004G005082P00LogDown)) + ((q11EdgeS004G005082P00LogK : Rat) * L2.hi))) = N3.frac (1582705785134) 1099511627776 := root129_rup_cert (1582705785134 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G005082P00LogPositive.lo = N3.frac (395676446283) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G005082P00LogPositive.hi = N3.frac (791352892567) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1582705785132 : Int) * 274877906944 = (395676446283 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogK : Rat) * L2.lo))) = q11EdgeS004G005082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1582705785134 : Int) * 549755813888 = (791352892567 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P00LogY * q11EdgeS004G005082P00LogP6) / ((1 : Rat) - (q11EdgeS004G005082P00LogY ^ 2))))) + ((q11EdgeS004G005082P00LogUp - q11EdgeS004G005082P00LogDown) / q11EdgeS004G005082P00LogDown)) + ((q11EdgeS004G005082P00LogK : Rat) * L2.hi))) = q11EdgeS004G005082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G005082P00LogValue : QI := ⟨((395676446283 : Rat) / 274877906944), ((791352892567 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082P00LogValue_exact : logI q11EdgeS004G005082P00LogArgument = q11EdgeS004G005082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P00LogArgument q11EdgeS004G005082P00LogK q11EdgeS004G005082P00LogPositive q11EdgeS004G005082P00LogValue q11EdgeS004G005082P00LogK_exact q11EdgeS004G005082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P00LogArgument = N3.frac (197610546376322573877539830724832751267681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (197610546376322573877539830724832751267681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197610546376322573877539830724832751267680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P00LogPositive.lo = N3.frac (395676446283) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G005082P00LogPositive.hi = N3.frac (791352892567) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G005082P00LogValue.lo = N3.frac (395676446283) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G005082P00LogValue.hi = N3.frac (791352892567) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (395676446283 : Int) * 274877906944 = (395676446283 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G005082P00LogPositive.lo = q11EdgeS004G005082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (791352892567 : Int) * 549755813888 = (791352892567 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G005082P00LogPositive.hi = q11EdgeS004G005082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P00AtanMagnitude : Rat := ((424702264046573386959 : Rat) / 131295595090000000000)
def q11EdgeS004G005082P00AtanReduced : Rat := ((131295595090000000000 : Rat) / 424702264046573386959)
def q11EdgeS004G005082P00AtanRatio : Rat := ((100480116313426613041 : Rat) / 1830104651276293547836)
def q11EdgeS004G005082P00AtanDown : Rat := ((60367616775 : Rat) / 1099511627776)
def q11EdgeS004G005082P00AtanUp : Rat := ((7545952097 : Rat) / 137438953472)
def q11EdgeS004G005082P00AtanIndex : Nat := 1
theorem q11EdgeS004G005082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P00AtanArgument = q11EdgeS004G005082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P00AtanArgument = N3.frac (424702264046573386959) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (424702264046573386959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424702264046573386959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P00AtanMagnitude = N3.frac (424702264046573386959) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (424702264046573386959 : Int) * 131295595090000000000 = (424702264046573386959 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P00AtanArgument = q11EdgeS004G005082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P00AtanMagnitude = q11EdgeS004G005082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P00AtanMagnitude = N3.frac (424702264046573386959) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (424702264046573386959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293406668956573386958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (424702264046573386959 : Int) = (131295595090000000000 : Int) * 1 * (424702264046573386959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P00AtanMagnitude) = N3.frac (131295595090000000000) (424702264046573386959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P00AtanReduced = N3.frac (131295595090000000000) (424702264046573386959) := rfl
  have hInt14 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 424702264046573386959 = (131295595090000000000 : Int) * 424702264046573386959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P00AtanMagnitude) = q11EdgeS004G005082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P00AtanIndex_exact : atIdx q11EdgeS004G005082P00AtanReduced = q11EdgeS004G005082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P00AtanReduced = N3.frac (131295595090000000000) (424702264046573386959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (424702264046573386959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424702264046573386958 rfl
  have hInt12 : (1 : Int) * 424702264046573386959 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 625662496673426613041 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (424702264046573386959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424702264046573386958 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131295595090000000000 : Int) * 8 < (3 : Int) * 424702264046573386959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223742031419720160876 rfl
  have hBridge25 : q11EdgeS004G005082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082P00AtanIndex]
theorem q11EdgeS004G005082P00AtanRatio_exact : (q11EdgeS004G005082P00AtanReduced - (q11EdgeS004G005082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P00AtanReduced * ((q11EdgeS004G005082P00AtanIndex : Rat) / 4)) = q11EdgeS004G005082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P00AtanReduced = N3.frac (131295595090000000000) (424702264046573386959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1698809056186293547836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (1 : Int) * 424702264046573386959) * (1698809056186293547836 : Int) = (100480116313426613041 : Int) * 424702264046573386959 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082P00AtanReduced - ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (100480116313426613041) (1698809056186293547836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (424702264046573386959 : Int) = (32823898772500000000 : Int) * 424702264046573386959 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082P00AtanReduced * ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (424702264046573386959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 424702264046573386959 + (32823898772500000000 : Int) * 1) * (424702264046573386959 : Int) = (457526162819073386959 : Int) * 1 * 424702264046573386959 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P00AtanReduced * ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (457526162819073386959) (424702264046573386959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1698809056186293547836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (424702264046573386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1830104651276293547836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (457526162819073386959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (100480116313426613041 : Int) * 424702264046573386959 * (1830104651276293547836 : Int) = (100480116313426613041 : Int) * 1698809056186293547836 * (457526162819073386959 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P00AtanReduced - ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P00AtanReduced * ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (100480116313426613041) (1830104651276293547836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P00AtanRatio = N3.frac (100480116313426613041) (1830104651276293547836) := rfl
  have hInt35 : (1830104651276293547836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1830104651276293547836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (100480116313426613041 : Int) * 1830104651276293547836 = (100480116313426613041 : Int) * 1830104651276293547836 := rfl
  have hBridge38 : ((q11EdgeS004G005082P00AtanReduced - ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P00AtanReduced * ((q11EdgeS004G005082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P00AtanDown_exact : rdn q11EdgeS004G005082P00AtanRatio = q11EdgeS004G005082P00AtanDown := by
  have hBridge1 : q11EdgeS004G005082P00AtanRatio = N3.frac (100480116313426613041) (1830104651276293547836) := rfl
  have hInt2 : 0 < (1830104651276293547836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60367616775 : Int) * 1830104651276293547836 ≤ (100480116313426613041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505203970859600877916 rfl
  have hInt4 : (100480116313426613041 : Int) * 1099511627776 < ((60367616775 : Int)+1) * 1830104651276293547836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324900680416692669919 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P00AtanRatio) = N3.frac (60367616775) 1099511627776 := root129_rdn_cert (60367616775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60367616775 : Int) * 1099511627776 = (60367616775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P00AtanRatio) = q11EdgeS004G005082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P00AtanUp_exact : rup q11EdgeS004G005082P00AtanRatio = q11EdgeS004G005082P00AtanUp := by
  have hBridge1 : q11EdgeS004G005082P00AtanRatio = N3.frac (100480116313426613041) (1830104651276293547836) := rfl
  have hInt2 : 0 < (1830104651276293547836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60367616776 : Int)-1) * 1830104651276293547836 < (100480116313426613041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505203970859600877915 rfl
  have hInt4 : (100480116313426613041 : Int) * 1099511627776 ≤ (60367616776 : Int) * 1830104651276293547836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324900680416692669920 rfl
  have hBridge5 : (rup q11EdgeS004G005082P00AtanRatio) = N3.frac (60367616776) 1099511627776 := root129_rup_cert (60367616776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P00AtanUp = N3.frac (7545952097) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60367616776 : Int) * 137438953472 = (7545952097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P00AtanRatio) = q11EdgeS004G005082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P00AtanH0 : Rat := ((198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G005082P00AtanH1 : Rat := ((164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G005082P00AtanH2 : Rat := ((135754974914000048772545811796149629024831307742668764232187279258495000877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G005082P00AtanH3 : Rat := ((16038918388831487313651214758132065151268285427111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G005082P00AtanH4 : Rat := ((13265385773365081569162311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P00AtanP1 : Rat := ((3644249155093261400625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082P00AtanP2 : Rat := ((13280551904397949585852243132596536750390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082P00AtanP3 : Rat := ((48397640056774431433651800866574200887381471686537590703369140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082P00AtanP4 : Rat := ((176373058885408005476330401867431693036010477076568353734649123041441606836090087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082P00AtanP5 : Rat := ((642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082P00AtanP6 : Rat := ((2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082P00AtanH6_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 6 0 = q11EdgeS004G005082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P00AtanH5_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 5 1 = q11EdgeS004G005082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3644249155093261400625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH6)) = q11EdgeS004G005082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P00AtanDown ^ 2) 5 0 q11EdgeS004G005082P00AtanH6 q11EdgeS004G005082P00AtanH5 q11EdgeS004G005082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8f19055698076c62 : q11EdgeS004G005082P00AtanH4 = N3.frac (13265385773365081569162311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanH4_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 4 2 = q11EdgeS004G005082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH4 = N3.frac (13265385773365081569162311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f19055698076c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3644249155093261400625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3644249155093261400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH5) = N3.frac (-3644249155093261400625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3644249155093261400625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265385773365081569162311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH5)) = N3.frac (13265385773365081569162311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265385773365081569162311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265385773365081569162311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH5)) = q11EdgeS004G005082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P00AtanDown ^ 2) 4 1 q11EdgeS004G005082P00AtanH5 q11EdgeS004G005082P00AtanH4 q11EdgeS004G005082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b5dda577be079431 : q11EdgeS004G005082P00AtanH3 = N3.frac (16038918388831487313651214758132065151268285427111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanH3_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 3 3 = q11EdgeS004G005082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH3 = N3.frac (16038918388831487313651214758132065151268285427111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5dda577be079431
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P00AtanH4 = N3.frac (13265385773365081569162311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f19055698076c62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3644249155093261400625 : Int) * (13265385773365081569162311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5371374544063540941331200249578294992424649375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH4) = N3.frac (-5371374544063540941331200249578294992424649375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5371374544063540941331200249578294992424649375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16038918388831487313651214758132065151268285427111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH4)) = N3.frac (16038918388831487313651214758132065151268285427111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16038918388831487313651214758132065151268285427111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16038918388831487313651214758132065151268285427111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH4)) = q11EdgeS004G005082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P00AtanDown ^ 2) 3 2 q11EdgeS004G005082P00AtanH4 q11EdgeS004G005082P00AtanH3 q11EdgeS004G005082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06d1318990d13292 : q11EdgeS004G005082P00AtanH2 = N3.frac (135754974914000048772545811796149629024831307742668764232187279258495000877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanH2_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 2 4 = q11EdgeS004G005082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH2 = N3.frac (135754974914000048772545811796149629024831307742668764232187279258495000877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06d1318990d13292
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P00AtanH3 = N3.frac (16038918388831487313651214758132065151268285427111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5dda577be079431
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3644249155093261400625 : Int) * (16038918388831487313651214758132065151268285427111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-58449814787108921073619152211019338776990463350779108635279648207344375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH3) = N3.frac (-58449814787108921073619152211019338776990463350779108635279648207344375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-58449814787108921073619152211019338776990463350779108635279648207344375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135754974914000048772545811796149629024831307742668764232187279258495000877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH3)) = N3.frac (135754974914000048772545811796149629024831307742668764232187279258495000877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135754974914000048772545811796149629024831307742668764232187279258495000877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135754974914000048772545811796149629024831307742668764232187279258495000877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH3)) = q11EdgeS004G005082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P00AtanDown ^ 2) 2 3 q11EdgeS004G005082P00AtanH3 q11EdgeS004G005082P00AtanH2 q11EdgeS004G005082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93fcc480d147d834 : q11EdgeS004G005082P00AtanH1 = N3.frac (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanH1_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 1 5 = q11EdgeS004G005082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH1 = N3.frac (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93fcc480d147d834
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P00AtanH2 = N3.frac (135754974914000048772545811796149629024831307742668764232187279258495000877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06d1318990d13292
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3644249155093261400625 : Int) * (135754974914000048772545811796149629024831307742668764232187279258495000877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-98944990526010314902320049061350650456478305728739104432494882453450224377737352829269924669625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH2) = N3.frac (-98944990526010314902320049061350650456478305728739104432494882453450224377737352829269924669625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-98944990526010314902320049061350650456478305728739104432494882453450224377737352829269924669625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH2)) = N3.frac (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH2)) = q11EdgeS004G005082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P00AtanDown ^ 2) 1 4 q11EdgeS004G005082P00AtanH2 q11EdgeS004G005082P00AtanH1 q11EdgeS004G005082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6147edf2e8c26371 : q11EdgeS004G005082P00AtanH0 = N3.frac (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanH0_exact : hsum (-q11EdgeS004G005082P00AtanDown ^ 2) 0 6 = q11EdgeS004G005082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge8 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (-3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P00AtanH0 = N3.frac (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6147edf2e8c26371
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P00AtanH1 = N3.frac (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93fcc480d147d834
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3644249155093261400625 : Int) * (164174166794332045399709711227871460873038813304276045972624719154950568211976110293280270920107477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-199430522876128242659665175084254199790904279548265074483741151420528264663050585736853974474587847719373538593518324375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH1) = N3.frac (-199430522876128242659665175084254199790904279548265074483741151420528264663050585736853974474587847719373538593518324375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-199430522876128242659665175084254199790904279548265074483741151420528264663050585736853974474587847719373538593518324375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH1)) = N3.frac (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P00AtanDown ^ 2)) * q11EdgeS004G005082P00AtanH1)) = q11EdgeS004G005082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P00AtanDown ^ 2) 0 5 q11EdgeS004G005082P00AtanH1 q11EdgeS004G005082P00AtanH0 q11EdgeS004G005082P00AtanH1_exact hBridge33
theorem q11EdgeS004G005082P00AtanP0_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f84f24d15c651d2c : q11EdgeS004G005082P00AtanP1 = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanP1_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP1 = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f84f24d15c651d2c
  have hBridge2 : q11EdgeS004G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge10 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3644249155093261400625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00AtanP0 * (q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3644249155093261400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3644249155093261400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P00AtanP0 * (q11EdgeS004G005082P00AtanDown ^ 2)) = q11EdgeS004G005082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00AtanDown ^ 2) 0 q11EdgeS004G005082P00AtanP0 q11EdgeS004G005082P00AtanP1 q11EdgeS004G005082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2aa005381e1b8d78 : q11EdgeS004G005082P00AtanP2 = N3.frac (13280551904397949585852243132596536750390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanP2_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP2 = N3.frac (13280551904397949585852243132596536750390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2aa005381e1b8d78
  have hBridge2 : q11EdgeS004G005082P00AtanP1 = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f84f24d15c651d2c
  have hBridge3 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge10 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3644249155093261400625 : Int) * (3644249155093261400625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13280551904397949585852243132596536750390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00AtanP1 * (q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (13280551904397949585852243132596536750390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13280551904397949585852243132596536750390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13280551904397949585852243132596536750390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P00AtanP1 * (q11EdgeS004G005082P00AtanDown ^ 2)) = q11EdgeS004G005082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00AtanDown ^ 2) 1 q11EdgeS004G005082P00AtanP1 q11EdgeS004G005082P00AtanP2 q11EdgeS004G005082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bdae1a143eca3fa2 : q11EdgeS004G005082P00AtanP3 = N3.frac (48397640056774431433651800866574200887381471686537590703369140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanP3_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP3 = N3.frac (48397640056774431433651800866574200887381471686537590703369140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdae1a143eca3fa2
  have hBridge2 : q11EdgeS004G005082P00AtanP2 = N3.frac (13280551904397949585852243132596536750390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2aa005381e1b8d78
  have hBridge3 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge10 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13280551904397949585852243132596536750390625 : Int) * (3644249155093261400625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48397640056774431433651800866574200887381471686537590703369140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00AtanP2 * (q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (48397640056774431433651800866574200887381471686537590703369140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48397640056774431433651800866574200887381471686537590703369140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48397640056774431433651800866574200887381471686537590703369140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P00AtanP2 * (q11EdgeS004G005082P00AtanDown ^ 2)) = q11EdgeS004G005082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00AtanDown ^ 2) 2 q11EdgeS004G005082P00AtanP2 q11EdgeS004G005082P00AtanP3 q11EdgeS004G005082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87d0cf6382fcd45f : q11EdgeS004G005082P00AtanP4 = N3.frac (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanP4_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP4 = N3.frac (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87d0cf6382fcd45f
  have hBridge2 : q11EdgeS004G005082P00AtanP3 = N3.frac (48397640056774431433651800866574200887381471686537590703369140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdae1a143eca3fa2
  have hBridge3 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge10 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48397640056774431433651800866574200887381471686537590703369140625 : Int) * (3644249155093261400625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00AtanP3 * (q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P00AtanP3 * (q11EdgeS004G005082P00AtanDown ^ 2)) = q11EdgeS004G005082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00AtanDown ^ 2) 3 q11EdgeS004G005082P00AtanP3 q11EdgeS004G005082P00AtanP4 q11EdgeS004G005082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3402b25cab8a23b : q11EdgeS004G005082P00AtanP5 = N3.frac (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanP5_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP5 = N3.frac (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3402b25cab8a23b
  have hBridge2 : q11EdgeS004G005082P00AtanP4 = N3.frac (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87d0cf6382fcd45f
  have hBridge3 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge10 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176373058885408005476330401867431693036010477076568353734649123041441606836090087890625 : Int) * (3644249155093261400625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00AtanP4 * (q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P00AtanP4 * (q11EdgeS004G005082P00AtanDown ^ 2)) = q11EdgeS004G005082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00AtanDown ^ 2) 4 q11EdgeS004G005082P00AtanP4 q11EdgeS004G005082P00AtanP5 q11EdgeS004G005082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1df43fda2b082124 : q11EdgeS004G005082P00AtanP6 = N3.frac (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanP6_exact : (q11EdgeS004G005082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P00AtanP6 = N3.frac (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1df43fda2b082124
  have hBridge2 : q11EdgeS004G005082P00AtanP5 = N3.frac (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3402b25cab8a23b
  have hBridge3 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60367616775 : Int) * (60367616775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3644249155093261400625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P00AtanDown ^ 2) = (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanDown) := pow_two q11EdgeS004G005082P00AtanDown
  have hBridge10 : (q11EdgeS004G005082P00AtanDown ^ 2) = N3.frac (3644249155093261400625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (642747370824362164291521191471508612930126360921484489051571380903108432502036330471970225067234039306640625 : Int) * (3644249155093261400625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P00AtanP5 * (q11EdgeS004G005082P00AtanDown ^ 2)) = N3.frac (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P00AtanP5 * (q11EdgeS004G005082P00AtanDown ^ 2)) = q11EdgeS004G005082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P00AtanDown ^ 2) 5 q11EdgeS004G005082P00AtanP5 q11EdgeS004G005082P00AtanP6 q11EdgeS004G005082P00AtanP5_exact hBridge19
def q11EdgeS004G005082P00AtanSeries : QI := ⟨((188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525 : Rat) / (1001 * 2 ^ 520)), ((188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G005082P00AtanShifted : QI := ⟨((491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961 : Rat) / (477313995361328125 * 2 ^ 520)), ((491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G005082P00AtanPositive : QI := ⟨((2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G005082P00AtanValue : QI := ⟨((1397444869695 : Rat) / 1099511627776), ((1397444869697 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9a543c75fd05ecbc : q11EdgeS004G005082P00AtanSeries.lo = N3.frac (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc4de61209375c75 : q11EdgeS004G005082P00AtanSeries.hi = N3.frac (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanSeries_exact : atser q11EdgeS004G005082P00AtanRatio = q11EdgeS004G005082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P00AtanRatio q11EdgeS004G005082P00AtanDown q11EdgeS004G005082P00AtanUp q11EdgeS004G005082P00AtanH0 q11EdgeS004G005082P00AtanP6 q11EdgeS004G005082P00AtanSeries
    q11EdgeS004G005082P00AtanDown_exact q11EdgeS004G005082P00AtanUp_exact q11EdgeS004G005082P00AtanH0_exact q11EdgeS004G005082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P00AtanDown = N3.frac (60367616775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P00AtanUp = N3.frac (7545952097) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G005082P00AtanH0 = N3.frac (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6147edf2e8c26371
  have hBridge7 : q11EdgeS004G005082P00AtanP6 = N3.frac (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1df43fda2b082124
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60367616775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60367616775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (60367616775 : Int) * (198633810089815833160846111069147660123596441768301945413477029302209338630633721400745838228096025172845170703308038665577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (11991049726060130546581294967771391472229219131422455183207750225181219015280299768912340961329845885535070401426756902940434720254175 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanH0) = N3.frac (11991049726060130546581294967771391472229219131422455183207750225181219015280299768912340961329845885535070401426756902940434720254175) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60367616775 : Int) * (2342331563065096990684463551998722096374336762854959440249567665381498066859109702933166425230878776423528614845335483551025390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) = N3.frac (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) / (13 : Rat)) = N3.frac (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((11991049726060130546581294967771391472229219131422455183207750225181219015280299768912340961329845885535070401426756902940434720254175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanH0) - ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) / (13 : Rat))) = N3.frac (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((11991049726060130546581294967771391472229219131422455183207750225181219015280299768912340961329845885535070401426756902940434720254175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (141400974159100519511845440653514140803650578644822246397154411183181709475554062464353484195634380871616480514229788367317616939544677734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188451765035521244384277961913516598720250782460380172846801061604492252395807807237064997666197247867343346476788031780701259380048039082053647375991795249275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanH0) + ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) / (13 : Rat))) = N3.frac (188451765035521244384277961913516598720250782460380172846801061604492252395807807237064997666197247867343346476788031780701259380048039082053647375991795249275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7545952097 : Int) * 1099511627776 - (60367616775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G005082P00AtanUp - q11EdgeS004G005082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((188451765035521244384277961913516598720250782460380172846801061604492252395807807237064997666197247867343346476788031780701259380048039082053647375991795249275 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanH0) + ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P00AtanUp - q11EdgeS004G005082P00AtanDown)) = N3.frac (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082P00AtanSeries.lo = N3.frac (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a543c75fd05ecbc
  have hBridge52 : q11EdgeS004G005082P00AtanSeries.hi = N3.frac (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc4de61209375c75
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanH0) - ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) / (13 : Rat))) = q11EdgeS004G005082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanH0) + ((q11EdgeS004G005082P00AtanDown * q11EdgeS004G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P00AtanUp - q11EdgeS004G005082P00AtanDown)) = q11EdgeS004G005082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1dea7020d2a9630 : q11EdgeS004G005082P00AtanShifted.lo = N3.frac (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7f10d0355e08845 : q11EdgeS004G005082P00AtanShifted.hi = N3.frac (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanShifted_exact : atanS q11EdgeS004G005082P00AtanReduced = q11EdgeS004G005082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P00AtanReduced q11EdgeS004G005082P00AtanRatio q11EdgeS004G005082P00AtanIndex q11EdgeS004G005082P00AtanSeries q11EdgeS004G005082P00AtanShifted
    q11EdgeS004G005082P00AtanIndex_exact q11EdgeS004G005082P00AtanRatio_exact q11EdgeS004G005082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P00AtanSeries.lo = N3.frac (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a543c75fd05ecbc
  have hBridge9 : q11EdgeS004G005082P00AtanSeries.hi = N3.frac (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc4de61209375c75
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (188451765035521222608527941412036593896052921819202489084611950301866307234028485027081738430871628356906780349093377551763260188660630515140638686111424155525 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082P00AtanSeries.lo) = N3.frac (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (188451765038646114683144270137129577547273741932434519587608697726502268512392804347623583051937674276509901939919018538753787409566382505708614949583391715451 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082P00AtanSeries.hi) = N3.frac (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P00AtanShifted.lo = N3.frac (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1dea7020d2a9630
  have hBridge21 : q11EdgeS004G005082P00AtanShifted.hi = N3.frac (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7f10d0355e08845
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082P00AtanSeries.lo) = q11EdgeS004G005082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082P00AtanSeries.hi) = q11EdgeS004G005082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6529b1d20a0a8865 : q11EdgeS004G005082P00AtanPositive.lo = N3.frac (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edfa16547ed5c5ad : q11EdgeS004G005082P00AtanPositive.hi = N3.frac (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P00AtanPositive_exact : atanP q11EdgeS004G005082P00AtanMagnitude = q11EdgeS004G005082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P00AtanMagnitude q11EdgeS004G005082P00AtanReduced q11EdgeS004G005082P00AtanShifted q11EdgeS004G005082P00AtanPositive
    q11EdgeS004G005082P00AtanReduced_exact q11EdgeS004G005082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P00AtanMagnitude = N3.frac (424702264046573386959) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (424702264046573386959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293406668956573386958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P00AtanShifted.lo = N3.frac (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1dea7020d2a9630
  have hBridge24 : q11EdgeS004G005082P00AtanShifted.hi = N3.frac (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7f10d0355e08845
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (491217187034113257734195945820987756641353629013693743746625990056420896560835108340372674828775694709232483495905450943969474110705592053172865187074850409566160189400924087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P00AtanShifted.hi) = N3.frac (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (491217187032623193074367763990160175247197314729792288290138595647203343425359865132829028327402833024539240568770099287760100241473116615310881232902866728658726392365989961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P00AtanShifted.lo) = N3.frac (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P00AtanPositive.lo = N3.frac (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6529b1d20a0a8865
  have hBridge46 : q11EdgeS004G005082P00AtanPositive.hi = N3.frac (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edfa16547ed5c5ad
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P00AtanShifted.hi) = q11EdgeS004G005082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P00AtanShifted.lo) = q11EdgeS004G005082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P00AtanValue_exact : atanI q11EdgeS004G005082P00AtanArgument = q11EdgeS004G005082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P00AtanArgument q11EdgeS004G005082P00AtanMagnitude q11EdgeS004G005082P00AtanPositive q11EdgeS004G005082P00AtanValue
    q11EdgeS004G005082P00AtanMagnitude_exact q11EdgeS004G005082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P00AtanArgument = N3.frac (424702264046573386959) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (424702264046573386959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424702264046573386959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P00AtanPositive.lo = N3.frac (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6529b1d20a0a8865
  have hBridge10 : q11EdgeS004G005082P00AtanPositive.hi = N3.frac (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edfa16547ed5c5ad
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1397444869695 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39127122921714379667634891076303932857305717166102312716436507207602488640309879963358651489736692889983137775175073319612179243693538959341809444251012630328577462766665728 rfl
  have hInt13 : (2082268699461497512262800568386278738573027794756520318240905379573869898348576186393916874915656233233731608281633781768278216495931307436505331699437921161932164225281966153 : Int) * 1099511627776 < ((1397444869695 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1599204876330304626273966552185909442827123626878451614419950822524512476460229734755718029719378337764035647630668742220501057657522100263849118614231675369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P00AtanPositive.lo) = N3.frac (1397444869695) 1099511627776 := root129_rdn_cert (1397444869695 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1397444869697 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39138552295696711693254482086729222041341135516694182524199983441357490384471269039803256307710309858743308576419121697366206824709167059681232612604078979257458715938258943 rfl
  have hInt17 : (2082268699462987576930820410213366414996892116256732840575814920703310221119733366250121096242531792992020234614814708577757684292193001952067881838115983038955552662609313719 : Int) * 1099511627776 ≤ (1397444869697 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1599193446956322294248346961175484153643088208527859744612187346290757474716068345679273424901404720795275476829424693842747030076506472163509695445878609020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G005082P00AtanPositive.hi) = N3.frac (1397444869697) 1099511627776 := root129_rup_cert (1397444869697 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P00AtanValue.lo = N3.frac (1397444869695) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P00AtanValue.hi = N3.frac (1397444869697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1397444869695 : Int) * 1099511627776 = (1397444869695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P00AtanPositive.lo) = q11EdgeS004G005082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1397444869697 : Int) * 1099511627776 = (1397444869697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P00AtanPositive.hi) = q11EdgeS004G005082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P00 : EV := ⟨⟨((121520018931 : Rat) / 549755813888), ((121520018933 : Rat) / 549755813888)⟩, ⟨((395676446283 : Rat) / 549755813888), ((791352892567 : Rat) / 1099511627776)⟩, ⟨((1397444869695 : Rat) / 1099511627776), ((1397444869697 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P00AtU_exact : edge q11EdgeS004G005082P00U q11EdgeS004G005082Y = q11EdgeS004G005082P00 := by
  refine q11Edge082_exact q11EdgeS004G005082P00U q11EdgeS004G005082Y q11EdgeS004G005082P00LogArgument q11EdgeS004G005082P00AtanArgument q11EdgeS004G005082P00LogValue q11EdgeS004G005082P00AtanValue q11EdgeS004G005082P00
    q11EdgeS004G005082P00LogArgument_exact q11EdgeS004G005082P00AtanArgument_exact q11EdgeS004G005082P00LogValue_exact q11EdgeS004G005082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P00U = N3.frac (424702264046573386959) (216436121822655205000) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (216436121822655205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216436121822655204999 rfl
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (424702264046573386959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424702264046573386959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P00LogValue.lo = N3.frac (395676446283) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G005082P00LogValue.hi = N3.frac (791352892567) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (395676446283 : Int) * (549755813888 : Int) = (395676446283 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) = N3.frac (395676446283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (791352892567 : Int) * (1099511627776 : Int) = (791352892567 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) = N3.frac (791352892567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P00AtanValue.lo = N3.frac (1397444869695) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P00AtanValue.hi = N3.frac (1397444869697) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((395676446283 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154079367605 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) - (1 : Rat)) = N3.frac (-154079367605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23797403261475226044394897408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (424702264046573386959 : Int) * (-154079367605 : Int) * (23797403261475226044394897408000 : Int) = (-13087571252941551145973134812639 : Int) * 216436121822655205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) - (1 : Rat))) = N3.frac (-13087571252941551145973134812639) (23797403261475226044394897408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1397444869695 : Int) * (371834425960550406943670272 : Int) = (286684930893863330933671875 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.lo) = N3.frac (286684930893863330933671875) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23797403261475226044394897408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23797403261475226044394897408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13087571252941551145973134812639 : Int) * 371834425960550406943670272 + (286684930893863330933671875 : Int) * 23797403261475226044394897408000) * (23797403261475226044394897408000 : Int) = (5260264324265702033781865187361 : Int) * 23797403261475226044394897408000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.lo)) = N3.frac (5260264324265702033781865187361) (23797403261475226044394897408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((791352892567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308158735209 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) - (1 : Rat)) = N3.frac (-308158735209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (424702264046573386959 : Int) * (-308158735209 : Int) * (237974032614752260443948974080000 : Int) = (-130875712528990809195684774739431 : Int) * 216436121822655205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) - (1 : Rat))) = N3.frac (-130875712528990809195684774739431) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1397444869697 : Int) * (371834425960550406943670272 : Int) = (286684930894273629668328125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.hi) = N3.frac (286684930894273629668328125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130875712528990809195684774739431 : Int) * 371834425960550406943670272 + (286684930894273629668328125 : Int) * 237974032614752260443948974080000) * (237974032614752260443948974080000 : Int) = (52602643243344313792045225260569 : Int) * 237974032614752260443948974080000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.hi)) = N3.frac (52602643243344313792045225260569) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23797403261475226044394897408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (243040037862 : Int) * 23797403261475226044394897408000 ≤ (5260264324265702033781865187361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19181515286147974544754670043136 rfl
  have hInt80 : (5260264324265702033781865187361 : Int) * 1099511627776 < ((243040037862 : Int)+1) * 23797403261475226044394897408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4615887975327251499640227364863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.lo))) = N3.frac (243040037862) 1099511627776 := root129_rdn_cert (243040037862 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (237974032614752260443948974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((243040037866 : Int)-1) * 237974032614752260443948974080000 < (52602643243344313792045225260569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233580199633672415925711398764543 rfl
  have hInt84 : (52602643243344313792045225260569 : Int) * 1099511627776 ≤ (243040037866 : Int) * 237974032614752260443948974080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4393832981079844518237575315456 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.hi))) = N3.frac (243040037866) 1099511627776 := root129_rup_cert (243040037866 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P00.g.lo = N3.frac (121520018931) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (243040037862 : Int) * 549755813888 = (121520018931 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.lo))) = q11EdgeS004G005082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P00.g.hi = N3.frac (121520018933) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (243040037866 : Int) * 549755813888 = (121520018933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P00AtanValue.hi))) = q11EdgeS004G005082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P00.l.lo = N3.frac (395676446283) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (395676446283 : Int) * 549755813888 = (395676446283 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.lo) = q11EdgeS004G005082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P00.l.hi = N3.frac (791352892567) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (791352892567 : Int) * 1099511627776 = (791352892567 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P00LogValue.hi) = q11EdgeS004G005082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P00.a.lo = N3.frac (1397444869695) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1397444869695 : Int) * 1099511627776 = (1397444869695 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P00AtanValue.lo = q11EdgeS004G005082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P00.a.hi = N3.frac (1397444869697) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1397444869697 : Int) * 1099511627776 = (1397444869697 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P00AtanValue.hi = q11EdgeS004G005082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P00_exact : edge (q11EdgeS004G005082X - pinnedEdge 0) q11EdgeS004G005082Y = q11EdgeS004G005082P00 := by
  rw [q11EdgeS004G005082P00U_exact]
  exact q11EdgeS004G005082P00AtU_exact

end Li2Lean.P0.Q11Data
end
