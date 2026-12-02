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
def q11EdgeS004G005082P01U : Rat := ((198823874409370743167 : Rat) / 108218060911327602500)
def q11EdgeS004G005082P01LogArgument : Rat := ((43840566357662538312053343277101877189889 : Rat) / 11711148707407811164520299078398006250000)
def q11EdgeS004G005082P01AtanArgument : Rat := ((198823874409370743167 : Rat) / 65647797545000000000)
theorem q11EdgeS004G005082P01U_exact : q11EdgeS004G005082X - pinnedEdge 1 = q11EdgeS004G005082P01U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (12 : Int) * 216436121822655205000) * (108218060911327602500 : Int) = (198823874409370743167 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 1) = N3.frac (198823874409370743167) (108218060911327602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P01U = N3.frac (198823874409370743167) (108218060911327602500) := rfl
  have hInt9 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (198823874409370743167 : Int) * 108218060911327602500 = (198823874409370743167 : Int) * 108218060911327602500 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 1) = q11EdgeS004G005082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P01LogArgument_exact : q11EdgeS004G005082P01U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P01LogArgument := by
  have hBridge1 : q11EdgeS004G005082P01U = N3.frac (198823874409370743167) (108218060911327602500) := rfl
  have hInt2 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (198823874409370743167 : Int) * (198823874409370743167 : Int) * (11711148707407811164520299078398006250000 : Int) = (39530933035153230285028343277101877189889 : Int) * 108218060911327602500 * 108218060911327602500 := rfl
  have hBridge6 : (q11EdgeS004G005082P01U * q11EdgeS004G005082P01U) = N3.frac (39530933035153230285028343277101877189889) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01U ^ 2) = (q11EdgeS004G005082P01U * q11EdgeS004G005082P01U) := pow_two q11EdgeS004G005082P01U
  have hBridge8 : (q11EdgeS004G005082P01U ^ 2) = N3.frac (39530933035153230285028343277101877189889) (11711148707407811164520299078398006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39530933035153230285028343277101877189889 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 11711148707407811164520299078398006250000) * (11711148707407811164520299078398006250000 : Int) = (43840566357662538312053343277101877189889 : Int) * 11711148707407811164520299078398006250000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P01U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (43840566357662538312053343277101877189889) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P01LogArgument = N3.frac (43840566357662538312053343277101877189889) (11711148707407811164520299078398006250000) := rfl
  have hInt23 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43840566357662538312053343277101877189889 : Int) * 11711148707407811164520299078398006250000 = (43840566357662538312053343277101877189889 : Int) * 11711148707407811164520299078398006250000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P01U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P01AtanArgument_exact : q11EdgeS004G005082P01U / q11EdgeS004G005082Y = q11EdgeS004G005082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P01U = N3.frac (198823874409370743167) (108218060911327602500) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (198823874409370743167 : Int) * 43287224364531041 * (65647797545000000000 : Int) = (198823874409370743167 : Int) * 108218060911327602500 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P01U / q11EdgeS004G005082Y) = N3.frac (198823874409370743167) (65647797545000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P01AtanArgument = N3.frac (198823874409370743167) (65647797545000000000) := rfl
  have hInt10 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198823874409370743167 : Int) * 65647797545000000000 = (198823874409370743167 : Int) * 65647797545000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P01U / q11EdgeS004G005082Y) = q11EdgeS004G005082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P01LogK : Int := 2
def q11EdgeS004G005082P01LogDown : Rat := ((257250663891 : Rat) / 274877906944)
def q11EdgeS004G005082P01LogUp : Rat := ((1029002655565 : Rat) / 1099511627776)
def q11EdgeS004G005082P01LogY : Rat := ((-17627243053 : Rat) / 532128570835)
theorem q11EdgeS004G005082P01LogK_exact : logRed q11EdgeS004G005082P01LogArgument = q11EdgeS004G005082P01LogK := by
  have hBridge1 : q11EdgeS004G005082P01LogArgument = N3.frac (43840566357662538312053343277101877189889) (11711148707407811164520299078398006250000) := rfl
  have hInt2 : (11711148707407811164520299078398006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4452582197404097071208053383168110880991 : Int) * 43840566357662538312053343277101877189889 + (16668196277344369012374131230605683812350 : Int) * 11711148707407811164520299078398006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P01LogArgument.num = (43840566357662538312053343277101877189889 : Int) ∧ q11EdgeS004G005082P01LogArgument.den = (11711148707407811164520299078398006250000 : Nat) := N3.canonical hInt2 (-4452582197404097071208053383168110880991) (16668196277344369012374131230605683812350) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 43840566357662538312053343277101877189889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (43840566357662538312053343277101877189889 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 43840566357662538312053343277101877189889 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11711148707407811164520299078398006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11711148707407811164520299078398006250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11711148707407811164520299078398006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43840566357662538312053343277101877189889 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (43840566357662538312053343277101877189889 : Int) * 11711148707407811164520299078398006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P01LogArgument / pow2z (2 : Int)) = N3.frac (43840566357662538312053343277101877189889) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (43840566357662538312053343277101877189889 : Int) * 3 ≤ (4 : Int) * 46844594829631244658081196313592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55856680245537363696164755423062468430333 rfl
  have hBridge42 : (q11EdgeS004G005082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt45 : (2 : Int) * 46844594829631244658081196313592025000000 ≤ (43840566357662538312053343277101877189889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37832509413725125619997637204121581569667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 133 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 43840566357662538312053343277101877189889 : Int) - (Nat.log2 11711148707407811164520299078398006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G005082P01LogDown_exact : rdn (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK) = q11EdgeS004G005082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogArgument = N3.frac (43840566357662538312053343277101877189889) (11711148707407811164520299078398006250000) := rfl
  have hInt10 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43840566357662538312053343277101877189889 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (43840566357662538312053343277101877189889 : Int) * 11711148707407811164520299078398006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK) = N3.frac (43840566357662538312053343277101877189889) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46844594829631244658081196313592025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1029002655564 : Int) * 46844594829631244658081196313592025000000 ≤ (43840566357662538312053343277101877189889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25106001949594708128990184147821938756864 rfl
  have hInt18 : (43840566357662538312053343277101877189889 : Int) * 1099511627776 < ((1029002655564 : Int)+1) * 46844594829631244658081196313592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21738592880036536529091012165770086243135 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK)) = N3.frac (1029002655564) 1099511627776 := root129_rdn_cert (1029002655564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P01LogDown = N3.frac (257250663891) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1029002655564 : Int) * 274877906944 = (257250663891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK)) = q11EdgeS004G005082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P01LogUp_exact : rup (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK) = q11EdgeS004G005082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogArgument = N3.frac (43840566357662538312053343277101877189889) (11711148707407811164520299078398006250000) := rfl
  have hInt10 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43840566357662538312053343277101877189889 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (43840566357662538312053343277101877189889 : Int) * 11711148707407811164520299078398006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK) = N3.frac (43840566357662538312053343277101877189889) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46844594829631244658081196313592025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1029002655565 : Int)-1) * 46844594829631244658081196313592025000000 < (43840566357662538312053343277101877189889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25106001949594708128990184147821938756863 rfl
  have hInt18 : (43840566357662538312053343277101877189889 : Int) * 1099511627776 ≤ (1029002655565 : Int) * 46844594829631244658081196313592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21738592880036536529091012165770086243136 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK)) = N3.frac (1029002655565) 1099511627776 := root129_rup_cert (1029002655565 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P01LogUp = N3.frac (1029002655565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1029002655565 : Int) * 1099511627776 = (1029002655565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P01LogArgument / pow2z q11EdgeS004G005082P01LogK)) = q11EdgeS004G005082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P01LogY_exact : logCoordinate q11EdgeS004G005082P01LogDown = q11EdgeS004G005082P01LogY := by
  have hBridge1 : q11EdgeS004G005082P01LogDown = N3.frac (257250663891) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((257250663891 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-17627243053 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P01LogDown - (1 : Rat)) = N3.frac (-17627243053) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((257250663891 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (532128570835 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P01LogDown + (1 : Rat)) = N3.frac (532128570835) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17627243053 : Int) * 274877906944 * (532128570835 : Int) = (-17627243053 : Int) * 274877906944 * (532128570835 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P01LogDown - (1 : Rat)) / (q11EdgeS004G005082P01LogDown + (1 : Rat))) = N3.frac (-17627243053) (532128570835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P01LogDown = ((q11EdgeS004G005082P01LogDown - (1 : Rat)) / (q11EdgeS004G005082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P01LogDown = N3.frac (-17627243053) (532128570835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt23 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17627243053 : Int) * 532128570835 = (-17627243053 : Int) * 532128570835 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P01LogDown = q11EdgeS004G005082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P01LogH0 : Rat := ((180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916 : Rat) / 180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875)
def q11EdgeS004G005082P01LogH1 : Rat := ((212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649 : Rat) / 636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875)
def q11EdgeS004G005082P01LogH2 : Rat := ((449888834091889426672880397163663988479865069908563330392382967453231136 : Rat) / 2247680923722479425769611545700723105681608942746062433819270413320796875)
def q11EdgeS004G005082P01LogH3 : Rat := ((7944605541355420681519859758899142110078953371103 : Rat) / 55564773028747650096971509739904491835683846533125)
def q11EdgeS004G005082P01LogH4 : Rat := ((3117565452166741569416756 : Rat) / 28032920773991061647125275)
def q11EdgeS004G005082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P01LogP1 : Rat := ((310719697649536760809 : Rat) / 283160815898899612597225)
def q11EdgeS004G005082P01LogP2 : Rat := ((96546730507419540439765913388248078334481 : Rat) / 80180047660530519620449509004191185910077700625)
def q11EdgeS004G005082P01LogP3 : Rat := ((29998970912316706457812060597361621017336103780954680394155129 : Rat) / 22703847714368479048177894401017405107895039825717802361810812255765625)
def q11EdgeS004G005082P01LogP4 : Rat := ((9321271171672294992598911826300379935639394801192740746733683022723294866913539361 : Rat) / 6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625)
def q11EdgeS004G005082P01LogP5 : Rat := ((2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049 : Rat) / 1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625)
def q11EdgeS004G005082P01LogP6 : Rat := ((899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641 : Rat) / 515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625)
theorem q11EdgeS004G005082P01LogH6_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 6 0 = q11EdgeS004G005082P01LogH6 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P01LogH5_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 5 1 = q11EdgeS004G005082P01LogH5 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310719697649536760809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 283160815898899612597225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH6)) = q11EdgeS004G005082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 5 0 q11EdgeS004G005082P01LogH6 q11EdgeS004G005082P01LogH5 q11EdgeS004G005082P01LogH6_exact hBridge32
theorem q11EdgeS004G005082P01LogH4_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 4 2 = q11EdgeS004G005082P01LogH4 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH4 = N3.frac (3117565452166741569416756) (28032920773991061647125275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3114768974887895738569475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310719697649536760809 : Int) * (1 : Int) * (3114768974887895738569475 : Int) = (310719697649536760809 : Int) * 283160815898899612597225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH5) = N3.frac (310719697649536760809) (3114768974887895738569475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3114768974887895738569475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28032920773991061647125275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3114768974887895738569475 + (310719697649536760809 : Int) * 9) * (28032920773991061647125275 : Int) = (3117565452166741569416756 : Int) * 9 * 3114768974887895738569475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH5)) = N3.frac (3117565452166741569416756) (28032920773991061647125275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28032920773991061647125275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28032920773991061647125275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3117565452166741569416756 : Int) * 28032920773991061647125275 = (3117565452166741569416756 : Int) * 28032920773991061647125275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH5)) = q11EdgeS004G005082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 4 1 q11EdgeS004G005082P01LogH5 q11EdgeS004G005082P01LogH4 q11EdgeS004G005082P01LogH5_exact hBridge32
theorem q11EdgeS004G005082P01LogH3_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 3 3 = q11EdgeS004G005082P01LogH3 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH3 = N3.frac (7944605541355420681519859758899142110078953371103) (55564773028747650096971509739904491835683846533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P01LogH4 = N3.frac (3117565452166741569416756) (28032920773991061647125275) := rfl
  have hInt19 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28032920773991061647125275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7937824718392521442424501391414927405097692361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310719697649536760809 : Int) * (3117565452166741569416756 : Int) * (7937824718392521442424501391414927405097692361875 : Int) = (968688994699891299336909640602100711608715604 : Int) * 283160815898899612597225 * 28032920773991061647125275 := rfl
  have hBridge23 : ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH4) = N3.frac (968688994699891299336909640602100711608715604) (7937824718392521442424501391414927405097692361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7937824718392521442424501391414927405097692361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55564773028747650096971509739904491835683846533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7937824718392521442424501391414927405097692361875 + (968688994699891299336909640602100711608715604 : Int) * 7) * (55564773028747650096971509739904491835683846533125 : Int) = (7944605541355420681519859758899142110078953371103 : Int) * 7 * 7937824718392521442424501391414927405097692361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH4)) = N3.frac (7944605541355420681519859758899142110078953371103) (55564773028747650096971509739904491835683846533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55564773028747650096971509739904491835683846533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55564773028747650096971509739904491835683846533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7944605541355420681519859758899142110078953371103 : Int) * 55564773028747650096971509739904491835683846533125 = (7944605541355420681519859758899142110078953371103 : Int) * 55564773028747650096971509739904491835683846533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH4)) = q11EdgeS004G005082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 3 2 q11EdgeS004G005082P01LogH4 q11EdgeS004G005082P01LogH3 q11EdgeS004G005082P01LogH4_exact hBridge32
theorem q11EdgeS004G005082P01LogH2_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 2 4 = q11EdgeS004G005082P01LogH2 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH2 = N3.frac (449888834091889426672880397163663988479865069908563330392382967453231136) (2247680923722479425769611545700723105681608942746062433819270413320796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P01LogH3 = N3.frac (7944605541355420681519859758899142110078953371103) (55564773028747650096971509739904491835683846533125) := rfl
  have hInt19 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55564773028747650096971509739904491835683846533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310719697649536760809 : Int) * (7944605541355420681519859758899142110078953371103 : Int) * (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) = (352649347393541518958088023519367343543281359350843628528884789071761 : Int) * 283160815898899612597225 * 55564773028747650096971509739904491835683846533125 := rfl
  have hBridge23 : ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH3) = N3.frac (352649347393541518958088023519367343543281359350843628528884789071761) (2247680923722479425769611545700723105681608942746062433819270413320796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2247680923722479425769611545700723105681608942746062433819270413320796875 + (352649347393541518958088023519367343543281359350843628528884789071761 : Int) * 5) * (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) = (449888834091889426672880397163663988479865069908563330392382967453231136 : Int) * 5 * 2247680923722479425769611545700723105681608942746062433819270413320796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH3)) = N3.frac (449888834091889426672880397163663988479865069908563330392382967453231136) (2247680923722479425769611545700723105681608942746062433819270413320796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449888834091889426672880397163663988479865069908563330392382967453231136 : Int) * 2247680923722479425769611545700723105681608942746062433819270413320796875 = (449888834091889426672880397163663988479865069908563330392382967453231136 : Int) * 2247680923722479425769611545700723105681608942746062433819270413320796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH3)) = q11EdgeS004G005082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 2 3 q11EdgeS004G005082P01LogH3 q11EdgeS004G005082P01LogH2 q11EdgeS004G005082P01LogH3_exact hBridge32
theorem q11EdgeS004G005082P01LogH1_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 1 5 = q11EdgeS004G005082P01LogH1 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH1 = N3.frac (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649) (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P01LogH2 = N3.frac (449888834091889426672880397163663988479865069908563330392382967453231136) (2247680923722479425769611545700723105681608942746062433819270413320796875) := rfl
  have hInt19 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2247680923722479425769611545700723105681608942746062433819270413320796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310719697649536760809 : Int) * (449888834091889426672880397163663988479865069908563330392382967453231136 : Int) * (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) = (139789322504934488833484582383632193129834903234165665150624690188934535895080816278223349024 : Int) * 283160815898899612597225 * 2247680923722479425769611545700723105681608942746062433819270413320796875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH2) = N3.frac (139789322504934488833484582383632193129834903234165665150624690188934535895080816278223349024) (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 + (139789322504934488833484582383632193129834903234165665150624690188934535895080816278223349024 : Int) * 3) * (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) = (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649 : Int) * 3 * 636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH2)) = N3.frac (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649) (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649 : Int) * 636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 = (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649 : Int) * 636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH2)) = q11EdgeS004G005082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 1 4 q11EdgeS004G005082P01LogH2 q11EdgeS004G005082P01LogH1 q11EdgeS004G005082P01LogH2_exact hBridge32
theorem q11EdgeS004G005082P01LogH0_exact : hsum (q11EdgeS004G005082P01LogY ^ 2) 0 6 = q11EdgeS004G005082P01LogH0 := by
  have hBridge1 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt2 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge6 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge8 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P01LogH0 = N3.frac (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916) (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P01LogH1 = N3.frac (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649) (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875) := rfl
  have hInt19 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (310719697649536760809 : Int) * (212291510736388141021488417477873930716627182215571168252488228043768497625665360837553361239649 : Int) * (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) = (65963154029573910283552750974993175108959125305728570095332270302359791018345464968091332527533855170644864240116041 : Int) * 283160815898899612597225 * 636455164241649619597964798686470895570492041937011007762012810060738689269310840063825413671875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH1) = N3.frac (65963154029573910283552750974993175108959125305728570095332270302359791018345464968091332527533855170644864240116041) (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 + (65963154029573910283552750974993175108959125305728570095332270302359791018345464968091332527533855170644864240116041 : Int) * 1) * (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) = (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916 : Int) * 1 * 180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH1)) = N3.frac (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916) (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916 : Int) * 180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 = (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916 : Int) * 180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P01LogY ^ 2) * q11EdgeS004G005082P01LogH1)) = q11EdgeS004G005082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 0 5 q11EdgeS004G005082P01LogH1 q11EdgeS004G005082P01LogH0 q11EdgeS004G005082P01LogH1_exact hBridge32
theorem q11EdgeS004G005082P01LogP0_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P01LogP0 := by
  have hBridge1 : q11EdgeS004G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P01LogP1_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P01LogP1 := by
  have hBridge1 : q11EdgeS004G005082P01LogP1 = N3.frac (310719697649536760809) (283160815898899612597225) := rfl
  have hBridge2 : q11EdgeS004G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt4 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge8 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge10 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (310719697649536760809 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 1 * 283160815898899612597225 := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogP0 * (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310719697649536760809 : Int) * 283160815898899612597225 = (310719697649536760809 : Int) * 283160815898899612597225 := rfl
  have hBridge19 : (q11EdgeS004G005082P01LogP0 * (q11EdgeS004G005082P01LogY ^ 2)) = q11EdgeS004G005082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 0 q11EdgeS004G005082P01LogP0 q11EdgeS004G005082P01LogP1 q11EdgeS004G005082P01LogP0_exact hBridge19
theorem q11EdgeS004G005082P01LogP2_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P01LogP2 := by
  have hBridge1 : q11EdgeS004G005082P01LogP2 = N3.frac (96546730507419540439765913388248078334481) (80180047660530519620449509004191185910077700625) := rfl
  have hBridge2 : q11EdgeS004G005082P01LogP1 = N3.frac (310719697649536760809) (283160815898899612597225) := rfl
  have hBridge3 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt4 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge8 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge10 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge9.trans hBridge8
  have hInt11 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80180047660530519620449509004191185910077700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310719697649536760809 : Int) * (310719697649536760809 : Int) * (80180047660530519620449509004191185910077700625 : Int) = (96546730507419540439765913388248078334481 : Int) * 283160815898899612597225 * 283160815898899612597225 := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogP1 * (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (96546730507419540439765913388248078334481) (80180047660530519620449509004191185910077700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80180047660530519620449509004191185910077700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80180047660530519620449509004191185910077700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96546730507419540439765913388248078334481 : Int) * 80180047660530519620449509004191185910077700625 = (96546730507419540439765913388248078334481 : Int) * 80180047660530519620449509004191185910077700625 := rfl
  have hBridge19 : (q11EdgeS004G005082P01LogP1 * (q11EdgeS004G005082P01LogY ^ 2)) = q11EdgeS004G005082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 1 q11EdgeS004G005082P01LogP1 q11EdgeS004G005082P01LogP2 q11EdgeS004G005082P01LogP1_exact hBridge19
theorem q11EdgeS004G005082P01LogP3_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P01LogP3 := by
  have hBridge1 : q11EdgeS004G005082P01LogP3 = N3.frac (29998970912316706457812060597361621017336103780954680394155129) (22703847714368479048177894401017405107895039825717802361810812255765625) := rfl
  have hBridge2 : q11EdgeS004G005082P01LogP2 = N3.frac (96546730507419540439765913388248078334481) (80180047660530519620449509004191185910077700625) := rfl
  have hBridge3 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt4 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge8 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge10 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge9.trans hBridge8
  have hInt11 : (80180047660530519620449509004191185910077700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22703847714368479048177894401017405107895039825717802361810812255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96546730507419540439765913388248078334481 : Int) * (310719697649536760809 : Int) * (22703847714368479048177894401017405107895039825717802361810812255765625 : Int) = (29998970912316706457812060597361621017336103780954680394155129 : Int) * 80180047660530519620449509004191185910077700625 * 283160815898899612597225 := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogP2 * (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (29998970912316706457812060597361621017336103780954680394155129) (22703847714368479048177894401017405107895039825717802361810812255765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22703847714368479048177894401017405107895039825717802361810812255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22703847714368479048177894401017405107895039825717802361810812255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29998970912316706457812060597361621017336103780954680394155129 : Int) * 22703847714368479048177894401017405107895039825717802361810812255765625 = (29998970912316706457812060597361621017336103780954680394155129 : Int) * 22703847714368479048177894401017405107895039825717802361810812255765625 := rfl
  have hBridge19 : (q11EdgeS004G005082P01LogP2 * (q11EdgeS004G005082P01LogY ^ 2)) = q11EdgeS004G005082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 2 q11EdgeS004G005082P01LogP2 q11EdgeS004G005082P01LogP3 q11EdgeS004G005082P01LogP2_exact hBridge19
theorem q11EdgeS004G005082P01LogP4_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P01LogP4 := by
  have hBridge1 : q11EdgeS004G005082P01LogP4 = N3.frac (9321271171672294992598911826300379935639394801192740746733683022723294866913539361) (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625) := rfl
  have hBridge2 : q11EdgeS004G005082P01LogP3 = N3.frac (29998970912316706457812060597361621017336103780954680394155129) (22703847714368479048177894401017405107895039825717802361810812255765625) := rfl
  have hBridge3 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt4 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge8 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge10 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge9.trans hBridge8
  have hInt11 : (22703847714368479048177894401017405107895039825717802361810812255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29998970912316706457812060597361621017336103780954680394155129 : Int) * (310719697649536760809 : Int) * (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 : Int) = (9321271171672294992598911826300379935639394801192740746733683022723294866913539361 : Int) * 22703847714368479048177894401017405107895039825717802361810812255765625 * 283160815898899612597225 := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogP3 * (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (9321271171672294992598911826300379935639394801192740746733683022723294866913539361) (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9321271171672294992598911826300379935639394801192740746733683022723294866913539361 : Int) * 6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 = (9321271171672294992598911826300379935639394801192740746733683022723294866913539361 : Int) * 6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 := rfl
  have hBridge19 : (q11EdgeS004G005082P01LogP3 * (q11EdgeS004G005082P01LogY ^ 2)) = q11EdgeS004G005082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 3 q11EdgeS004G005082P01LogP3 q11EdgeS004G005082P01LogP4 q11EdgeS004G005082P01LogP3_exact hBridge19
theorem q11EdgeS004G005082P01LogP5_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P01LogP5 := by
  have hBridge1 : q11EdgeS004G005082P01LogP5 = N3.frac (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049) (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625) := rfl
  have hBridge2 : q11EdgeS004G005082P01LogP4 = N3.frac (9321271171672294992598911826300379935639394801192740746733683022723294866913539361) (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625) := rfl
  have hBridge3 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt4 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge8 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge10 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge9.trans hBridge8
  have hInt11 : (6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9321271171672294992598911826300379935639394801192740746733683022723294866913539361 : Int) * (310719697649536760809 : Int) * (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 : Int) = (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049 : Int) * 6428840042844945652504694936226978743136283251889000078404169798593320093629402424887125390625 * 283160815898899612597225 := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogP4 * (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049) (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049 : Int) * 1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 = (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049 : Int) * 1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 := rfl
  have hBridge19 : (q11EdgeS004G005082P01LogP4 * (q11EdgeS004G005082P01LogY ^ 2)) = q11EdgeS004G005082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 4 q11EdgeS004G005082P01LogP4 q11EdgeS004G005082P01LogP5 q11EdgeS004G005082P01LogP4_exact hBridge19
theorem q11EdgeS004G005082P01LogP6_exact : (q11EdgeS004G005082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P01LogP6 := by
  have hBridge1 : q11EdgeS004G005082P01LogP6 = N3.frac (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641) (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625) := rfl
  have hBridge2 : q11EdgeS004G005082P01LogP5 = N3.frac (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049) (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625) := rfl
  have hBridge3 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hInt4 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge8 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge10 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge9.trans hBridge8
  have hInt11 : (1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2896302560171358766865285774337578500780103491531212038884491082832930613443275165210290721009463703049 : Int) * (310719697649536760809 : Int) * (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 : Int) = (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641 : Int) * 1820395591815491553556785227254034099564057991101349609850675822222956254230561784514183813057284380006374398916015625 * 283160815898899612597225 := rfl
  have hBridge15 : (q11EdgeS004G005082P01LogP5 * (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641) (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641 : Int) * 515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 = (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641 : Int) * 515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 := rfl
  have hBridge19 : (q11EdgeS004G005082P01LogP5 * (q11EdgeS004G005082P01LogY ^ 2)) = q11EdgeS004G005082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01LogY ^ 2) 5 q11EdgeS004G005082P01LogP5 q11EdgeS004G005082P01LogP6 q11EdgeS004G005082P01LogP5_exact hBridge19
def q11EdgeS004G005082P01LogPositive : QI := ⟨((1451375461175 : Rat) / 1099511627776), ((1451375461177 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P01LogPositive_exact : logPos q11EdgeS004G005082P01LogArgument q11EdgeS004G005082P01LogK = q11EdgeS004G005082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P01LogArgument q11EdgeS004G005082P01LogK q11EdgeS004G005082P01LogDown q11EdgeS004G005082P01LogUp q11EdgeS004G005082P01LogY q11EdgeS004G005082P01LogH0 q11EdgeS004G005082P01LogP6 q11EdgeS004G005082P01LogPositive
    q11EdgeS004G005082P01LogDown_exact q11EdgeS004G005082P01LogUp_exact q11EdgeS004G005082P01LogY_exact q11EdgeS004G005082P01LogH0_exact q11EdgeS004G005082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P01LogDown = N3.frac (257250663891) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G005082P01LogUp = N3.frac (1029002655565) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P01LogY = N3.frac (-17627243053) (532128570835) := rfl
  have hBridge7 : q11EdgeS004G005082P01LogH0 = N3.frac (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916) (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875) := rfl
  have hBridge8 : q11EdgeS004G005082P01LogP6 = N3.frac (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641) (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (257250663891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257250663890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (532128570835 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532128570834 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17627243053 : Int) * 1 < (0 : Int) * 532128570835 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17627243052 rfl
  have hBridge16 : q11EdgeS004G005082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082P01LogY) = N3.frac (17627243053) (532128570835) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17627243053) (532128570835))
  have hInt18 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17627243053 : Int) * (180285126743763237712405290249124369031950700244339339945312238670375028959843962131872288825198687475801710356925662916 : Int) * (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) = (-3177929747953225043042783764464326173351461315920516032625610559018246186137083297453040873077193095152543804494636042073480722548 : Int) * 532128570835 * 180219163589733663802121737498149375856841741119033611375216906400072669168825616666904197492671153620631065492685546875 := rfl
  have hBridge22 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0) = N3.frac (-3177929747953225043042783764464326173351461315920516032625610559018246186137083297453040873077193095152543804494636042073480722548) (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3177929747953225043042783764464326173351461315920516032625610559018246186137083297453040873077193095152543804494636042073480722548 : Int) * (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) = (-6355859495906450086085567528928652346702922631841032065251221118036492372274166594906081746154386190305087608989272084146961445096 : Int) * 1 * 95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) = N3.frac (-6355859495906450086085567528928652346702922631841032065251221118036492372274166594906081746154386190305087608989272084146961445096) (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274293494678834301665332034410175153333586144594479589593684033939857954073538520972844686672068018459435402664697340062081197104524642293404403076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17627243053 : Int) * (899938255798023847375193425026485088207446097598687172249915918515826993480865243994364734988738658181559432465705717006641 : Int) * (274293494678834301665332034410175153333586144594479589593684033939857954073538520972844686672068018459435402664697340062081197104524642293404403076171875 : Int) = (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * 532128570835 * 515464701037234810187396944132690911489283940347212515583896544828074799934339295158821063139782986539731570706721269489380991291054931640625 := rfl
  have hBridge32 : ((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) = N3.frac (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973) (274293494678834301665332034410175153333586144594479589593684033939857954073538520972844686672068018459435402664697340062081197104524642293404403076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (532128570835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17627243053 : Int) * (-17627243053 : Int) * (283160815898899612597225 : Int) = (310719697649536760809 : Int) * 532128570835 * 532128570835 := rfl
  have hBridge37 : (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) = N3.frac (310719697649536760809) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082P01LogY ^ 2) = (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogY) := pow_two q11EdgeS004G005082P01LogY
  have hBridge39 : (q11EdgeS004G005082P01LogY ^ 2) = N3.frac (310719697649536760809) (283160815898899612597225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 283160815898899612597225 - (310719697649536760809 : Int) * 1) * (283160815898899612597225 : Int) = (282850096201250075836416 : Int) * 1 * 283160815898899612597225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2)) = N3.frac (282850096201250075836416) (283160815898899612597225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (274293494678834301665332034410175153333586144594479589593684033939857954073538520972844686672068018459435402664697340062081197104524642293404403076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (283160815898899612597225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (273992505322438774273197986429298717119781211928116502973562037511755685675369758524008426528203240015663163974672234861724391514585089808793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (282850096201250075836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * 283160815898899612597225 * (273992505322438774273197986429298717119781211928116502973562037511755685675369758524008426528203240015663163974672234861724391514585089808793600000000000 : Int) = (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * 274293494678834301665332034410175153333586144594479589593684033939857954073538520972844686672068018459435402664697340062081197104524642293404403076171875 * (282850096201250075836416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))) = N3.frac (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973) (273992505322438774273197986429298717119781211928116502973562037511755685675369758524008426528203240015663163974672234861724391514585089808793600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (273992505322438774273197986429298717119781211928116502973562037511755685675369758524008426528203240015663163974672234861724391514585089808793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * (136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 : Int) = (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * 1 * 273992505322438774273197986429298717119781211928116502973562037511755685675369758524008426528203240015663163974672234861724391514585089808793600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2)))) = N3.frac (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973) (136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G005082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1029002655565 : Int) * 274877906944 - (257250663891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G005082P01LogUp - q11EdgeS004G005082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1029002655564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (257250663891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1029002655564 : Int) = (1 : Int) * 1099511627776 * (257250663891 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082P01LogUp - q11EdgeS004G005082P01LogDown) / q11EdgeS004G005082P01LogDown) = N3.frac (1) (1029002655564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (301391755854682651700517785072228588831759333120928153270918241262931254242906734376409269181023564017229480372139458347896830666043598789672960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6355859495906450086085567528928652346702922631841032065251221118036492372274166594906081746154386190305087608989272084146961445096 : Int) * 136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 - (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * 95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625) * (301391755854682651700517785072228588831759333120928153270918241262931254242906734376409269181023564017229480372139458347896830666043598789672960000000000 : Int) = (-19975060776208535806291645572246218127981618339892264346564407567301754107235476959992819134592770850756002992934281732814779055936965724948746640446451 : Int) * 95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 * 136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) = N3.frac (-19975060776208535806291645572246218127981618339892264346564407567301754107235476959992819134592770850756002992934281732814779055936965724948746640446451) (301391755854682651700517785072228588831759333120928153270918241262931254242906734376409269181023564017229480372139458347896830666043598789672960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (301391755854682651700517785072228588831759333120928153270918241262931254242906734376409269181023564017229480372139458347896830666043598789672960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19975060776208535806291645572246218127981618339892264346564407567301754107235476959992819134592770850756002992934281732814779055936965724948746640446451 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 301391755854682651700517785072228588831759333120928153270918241262931254242906734376409269181023564017229480372139458347896830666043598789672960000000000) * (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 : Int) = (19425909709626992373610691715949873631006172645376813143548656466779323788124765377486820248951418580440348239720932046898097157229007214270536049367695975726393 : Int) * 301391755854682651700517785072228588831759333120928153270918241262931254242906734376409269181023564017229480372139458347896830666043598789672960000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogK : Rat) * L2.lo)) = N3.frac (19425909709626992373610691715949873631006172645376813143548656466779323788124765377486820248951418580440348239720932046898097157229007214270536049367695975726393) (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (502319593091137752834196308453714314719598888534880255451530402104885423738177890627348781968372606695382467286899097246494717776739331316121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6355859495906450086085567528928652346702922631841032065251221118036492372274166594906081746154386190305087608989272084146961445096 : Int) * 136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 + (15863430367644652834772710585829385612112796446768418438962544754492225441385458160628815745978429545663435118637733760847696522114973 : Int) * 95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625) * (502319593091137752834196308453714314719598888534880255451530402104885423738177890627348781968372606695382467286899097246494717776739331316121600000000000 : Int) = (-33291767960347559560820919924349576091636152937071612755446838669201188293000466733711711987494591573315356184381986219826107556551561962031469905234283 : Int) * 95899765958084042797311412415577255832048449258444409237422971340800634184950942732297286855637691362777144651426045204654150390625 * 136996252661219387136598993214649358559890605964058251486781018755877842837684879262004213264101620007831581987336117430862195757292544904396800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) = N3.frac (-33291767960347559560820919924349576091636152937071612755446838669201188293000466733711711987494591573315356184381986219826107556551561962031469905234283) (502319593091137752834196308453714314719598888534880255451530402104885423738177890627348781968372606695382467286899097246494717776739331316121600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (502319593091137752834196308453714314719598888534880255451530402104885423738177890627348781968372606695382467286899097246494717776739331316121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1029002655564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1506958779273413258502588925361142944158796665604640766354591206314656271214533671882046345905117820086147401860697291739484153330217993948364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-33291767960347559560820919924349576091636152937071612755446838669201188293000466733711711987494591573315356184381986219826107556551561962031469905234283 : Int) * 1029002655564 + (1 : Int) * 502319593091137752834196308453714314719598888534880255451530402104885423738177890627348781968372606695382467286899097246494717776739331316121600000000000) * (1506958779273413258502588925361142944158796665604640766354591206314656271214533671882046345905117820086147401860697291739484153330217993948364800000000000 : Int) = (-99875303879578193852297337299683690504055222634290132992553727778239042350191145999249184266840803235521199014912822630983616237951193609051209715702849 : Int) * 502319593091137752834196308453714314719598888534880255451530402104885423738177890627348781968372606695382467286899097246494717776739331316121600000000000 * 1029002655564 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogUp - q11EdgeS004G005082P01LogDown) / q11EdgeS004G005082P01LogDown)) = N3.frac (-99875303879578193852297337299683690504055222634290132992553727778239042350191145999249184266840803235521199014912822630983616237951193609051209715702849) (1506958779273413258502588925361142944158796665604640766354591206314656271214533671882046345905117820086147401860697291739484153330217993948364800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1506958779273413258502588925361142944158796665604640766354591206314656271214533671882046345905117820086147401860697291739484153330217993948364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-99875303879578193852297337299683690504055222634290132992553727778239042350191145999249184266840803235521199014912822630983616237951193609051209715702849 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1506958779273413258502588925361142944158796665604640766354591206314656271214533671882046345905117820086147401860697291739484153330217993948364800000000000) * (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 : Int) = (19425909709641293986717867576497668813162989509789835356718440679567204742408900350273384935948997861319478206923752571051051979938528987699945148910565526389447 : Int) * 1506958779273413258502588925361142944158796665604640766354591206314656271214533671882046345905117820086147401860697291739484153330217993948364800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogUp - q11EdgeS004G005082P01LogDown) / q11EdgeS004G005082P01LogDown)) + ((q11EdgeS004G005082P01LogK : Rat) * L2.hi)) = N3.frac (19425909709641293986717867576497668813162989509789835356718440679567204742408900350273384935948997861319478206923752571051051979938528987699945148910565526389447) (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1451375461175 : Int) * 14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 ≤ (19425909709626992373610691715949873631006172645376813143548656466779323788124765377486820248951418580440348239720932046898097157229007214270536049367695975726393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5472418867367764286632791295475542531829049958970961139978227051466141138277618227650111850051773035209964772355972681614386457558754002763697821610951435091968 rfl
  have hInt115 : (19425909709626992373610691715949873631006172645376813143548656466779323788124765377486820248951418580440348239720932046898097157229007214270536049367695975726393 : Int) * 1099511627776 < ((1451375461175 : Int)+1) * 14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9243975461474162065931553678754369032221698728574358843953327697700424010301812161822996996677893176568818448939899308029013477306656094388302178389048564908031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogK : Rat) * L2.lo))) = N3.frac (1451375461175) 1099511627776 := root129_rdn_cert (1451375461175 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1451375461177 : Int)-1) * 14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 < (19425909709641293986717867576497668813162989509789835356718440679567204742408900350273384935948997861319478206923752571051051979938528987699945148910565526389447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6480814445819345511268306102337772053268641645381145617116415352957060730343389462005340294345809369265869600856981409506762440577208773818614965171155078479871 rfl
  have hInt119 : (19425909709641293986717867576497668813162989509789835356718440679567204742408900350273384935948997861319478206923752571051051979938528987699945148910565526389447 : Int) * 1099511627776 ≤ (1451375461177 : Int) * 14716394328841926352564344974229911564050748687545319983931554749166565148579430389473108846729666211778783221295871989643399934865410097152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8235579883022580841296038871892139510782107042164174366815139396209504418236040927467768552383856842512913620438890580136637494288201323333385034828844921520128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogUp - q11EdgeS004G005082P01LogDown) / q11EdgeS004G005082P01LogDown)) + ((q11EdgeS004G005082P01LogK : Rat) * L2.hi))) = N3.frac (1451375461177) 1099511627776 := root129_rup_cert (1451375461177 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082P01LogPositive.lo = N3.frac (1451375461175) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082P01LogPositive.hi = N3.frac (1451375461177) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1451375461175 : Int) * 1099511627776 = (1451375461175 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogK : Rat) * L2.lo))) = q11EdgeS004G005082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1451375461177 : Int) * 1099511627776 = (1451375461177 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082P01LogY * q11EdgeS004G005082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P01LogY) * q11EdgeS004G005082P01LogP6) / ((1 : Rat) - (q11EdgeS004G005082P01LogY ^ 2))))) + ((q11EdgeS004G005082P01LogUp - q11EdgeS004G005082P01LogDown) / q11EdgeS004G005082P01LogDown)) + ((q11EdgeS004G005082P01LogK : Rat) * L2.hi))) = q11EdgeS004G005082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082P01LogValue : QI := ⟨((1451375461175 : Rat) / 1099511627776), ((1451375461177 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P01LogValue_exact : logI q11EdgeS004G005082P01LogArgument = q11EdgeS004G005082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P01LogArgument q11EdgeS004G005082P01LogK q11EdgeS004G005082P01LogPositive q11EdgeS004G005082P01LogValue q11EdgeS004G005082P01LogK_exact q11EdgeS004G005082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P01LogArgument = N3.frac (43840566357662538312053343277101877189889) (11711148707407811164520299078398006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11711148707407811164520299078398006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11711148707407811164520299078398006249999 rfl
  have hInt7 : (0 : Int) * 11711148707407811164520299078398006250000 < (43840566357662538312053343277101877189889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43840566357662538312053343277101877189888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P01LogPositive.lo = N3.frac (1451375461175) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082P01LogPositive.hi = N3.frac (1451375461177) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082P01LogValue.lo = N3.frac (1451375461175) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082P01LogValue.hi = N3.frac (1451375461177) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1451375461175 : Int) * 1099511627776 = (1451375461175 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082P01LogPositive.lo = q11EdgeS004G005082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1451375461177 : Int) * 1099511627776 = (1451375461177 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082P01LogPositive.hi = q11EdgeS004G005082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P01AtanMagnitude : Rat := ((198823874409370743167 : Rat) / 65647797545000000000)
def q11EdgeS004G005082P01AtanReduced : Rat := ((65647797545000000000 : Rat) / 198823874409370743167)
def q11EdgeS004G005082P01AtanRatio : Rat := ((63767315770629256833 : Rat) / 860943295182482972668)
def q11EdgeS004G005082P01AtanDown : Rat := ((10179663625 : Rat) / 137438953472)
def q11EdgeS004G005082P01AtanUp : Rat := ((81437309001 : Rat) / 1099511627776)
def q11EdgeS004G005082P01AtanIndex : Nat := 1
theorem q11EdgeS004G005082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P01AtanArgument = q11EdgeS004G005082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P01AtanArgument = N3.frac (198823874409370743167) (65647797545000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt5 : (0 : Int) * 65647797545000000000 ≤ (198823874409370743167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198823874409370743167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P01AtanMagnitude = N3.frac (198823874409370743167) (65647797545000000000) := rfl
  have hInt8 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198823874409370743167 : Int) * 65647797545000000000 = (198823874409370743167 : Int) * 65647797545000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P01AtanArgument = q11EdgeS004G005082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P01AtanMagnitude = q11EdgeS004G005082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P01AtanMagnitude = N3.frac (198823874409370743167) (65647797545000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt5 : (1 : Int) * 65647797545000000000 < (198823874409370743167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133176076864370743166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65647797545000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65647797545000000000 * (198823874409370743167 : Int) = (65647797545000000000 : Int) * 1 * (198823874409370743167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P01AtanMagnitude) = N3.frac (65647797545000000000) (198823874409370743167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P01AtanReduced = N3.frac (65647797545000000000) (198823874409370743167) := rfl
  have hInt14 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65647797545000000000 : Int) * 198823874409370743167 = (65647797545000000000 : Int) * 198823874409370743167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P01AtanMagnitude) = q11EdgeS004G005082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P01AtanIndex_exact : atIdx q11EdgeS004G005082P01AtanReduced = q11EdgeS004G005082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P01AtanReduced = N3.frac (65647797545000000000) (198823874409370743167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (198823874409370743167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198823874409370743166 rfl
  have hInt12 : (1 : Int) * 198823874409370743167 ≤ (65647797545000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326358505950629256833 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (198823874409370743167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198823874409370743166 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (65647797545000000000 : Int) * 8 < (3 : Int) * 198823874409370743167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71289242868112229500 rfl
  have hBridge25 : q11EdgeS004G005082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082P01AtanIndex]
theorem q11EdgeS004G005082P01AtanRatio_exact : (q11EdgeS004G005082P01AtanReduced - (q11EdgeS004G005082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P01AtanReduced * ((q11EdgeS004G005082P01AtanIndex : Rat) / 4)) = q11EdgeS004G005082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P01AtanReduced = N3.frac (65647797545000000000) (198823874409370743167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (795295497637482972668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65647797545000000000 : Int) * 4 - (1 : Int) * 198823874409370743167) * (795295497637482972668 : Int) = (63767315770629256833 : Int) * 198823874409370743167 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082P01AtanReduced - ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (63767315770629256833) (795295497637482972668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65647797545000000000 : Int) * (1 : Int) * (198823874409370743167 : Int) = (16411949386250000000 : Int) * 198823874409370743167 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082P01AtanReduced * ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (16411949386250000000) (198823874409370743167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 198823874409370743167 + (16411949386250000000 : Int) * 1) * (198823874409370743167 : Int) = (215235823795620743167 : Int) * 1 * 198823874409370743167 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P01AtanReduced * ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (215235823795620743167) (198823874409370743167) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (795295497637482972668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198823874409370743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (860943295182482972668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215235823795620743167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63767315770629256833 : Int) * 198823874409370743167 * (860943295182482972668 : Int) = (63767315770629256833 : Int) * 795295497637482972668 * (215235823795620743167 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P01AtanReduced - ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P01AtanReduced * ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63767315770629256833) (860943295182482972668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P01AtanRatio = N3.frac (63767315770629256833) (860943295182482972668) := rfl
  have hInt35 : (860943295182482972668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (860943295182482972668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63767315770629256833 : Int) * 860943295182482972668 = (63767315770629256833 : Int) * 860943295182482972668 := rfl
  have hBridge38 : ((q11EdgeS004G005082P01AtanReduced - ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P01AtanReduced * ((q11EdgeS004G005082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P01AtanDown_exact : rdn q11EdgeS004G005082P01AtanRatio = q11EdgeS004G005082P01AtanDown := by
  have hBridge1 : q11EdgeS004G005082P01AtanRatio = N3.frac (63767315770629256833) (860943295182482972668) := rfl
  have hInt2 : 0 < (860943295182482972668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81437309000 : Int) * 860943295182482972668 ≤ (63767315770629256833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616692799858530181408 rfl
  have hInt4 : (63767315770629256833 : Int) * 1099511627776 < ((81437309000 : Int)+1) * 860943295182482972668 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244250495323952791259 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P01AtanRatio) = N3.frac (81437309000) 1099511627776 := root129_rdn_cert (81437309000 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81437309000 : Int) * 137438953472 = (10179663625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P01AtanRatio) = q11EdgeS004G005082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P01AtanUp_exact : rup q11EdgeS004G005082P01AtanRatio = q11EdgeS004G005082P01AtanUp := by
  have hBridge1 : q11EdgeS004G005082P01AtanRatio = N3.frac (63767315770629256833) (860943295182482972668) := rfl
  have hInt2 : 0 < (860943295182482972668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81437309001 : Int)-1) * 860943295182482972668 < (63767315770629256833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616692799858530181407 rfl
  have hInt4 : (63767315770629256833 : Int) * 1099511627776 ≤ (81437309001 : Int) * 860943295182482972668 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244250495323952791260 rfl
  have hBridge5 : (rup q11EdgeS004G005082P01AtanRatio) = N3.frac (81437309001) 1099511627776 := root129_rup_cert (81437309001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P01AtanUp = N3.frac (81437309001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81437309001 : Int) * 1099511627776 = (81437309001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P01AtanRatio) = q11EdgeS004G005082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P01AtanH0 : Rat := ((1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS004G005082P01AtanH1 : Rat := ((29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS004G005082P01AtanH2 : Rat := ((4652585960924874317840576429684553191043512444300226569976564503879797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G005082P01AtanH3 : Rat := ((35174334692505414986441663700787530685650588319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G005082P01AtanH4 : Rat := ((206851495282601056136999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G005082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P01AtanP1 : Rat := ((103625551518148140625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G005082P01AtanP2 : Rat := ((10738254927440374412259714383144775390625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G005082P01AtanP3 : Rat := ((1112757589198480642327188350322200674844790068210601806640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G005082P01AtanP4 : Rat := ((115310118886697480733539143979807389066972609626599380566520471632480621337890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G005082P01AtanP5 : Rat := ((11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G005082P01AtanP6 : Rat := ((1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G005082P01AtanH6_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 6 0 = q11EdgeS004G005082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P01AtanH5_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 5 1 = q11EdgeS004G005082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-103625551518148140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH6)) = q11EdgeS004G005082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P01AtanDown ^ 2) 5 0 q11EdgeS004G005082P01AtanH6 q11EdgeS004G005082P01AtanH5 q11EdgeS004G005082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a394d53c75d0f271 : q11EdgeS004G005082P01AtanH4 = N3.frac (206851495282601056136999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanH4_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 4 2 = q11EdgeS004G005082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH4 = N3.frac (206851495282601056136999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a394d53c75d0f271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-103625551518148140625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-103625551518148140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH5) = N3.frac (-103625551518148140625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-103625551518148140625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206851495282601056136999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH5)) = N3.frac (206851495282601056136999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206851495282601056136999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206851495282601056136999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH5)) = q11EdgeS004G005082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P01AtanDown ^ 2) 4 1 q11EdgeS004G005082P01AtanH5 q11EdgeS004G005082P01AtanH4 q11EdgeS004G005082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e8c9bf2acce5800d : q11EdgeS004G005082P01AtanH3 = N3.frac (35174334692505414986441663700787530685650588319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanH3_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 3 3 = q11EdgeS004G005082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH3 = N3.frac (35174334692505414986441663700787530685650588319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e8c9bf2acce5800d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P01AtanH4 = N3.frac (206851495282601056136999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a394d53c75d0f271
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-103625551518148140625 : Int) * (206851495282601056136999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-21435100281013152821559149012496277117484375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH4) = N3.frac (-21435100281013152821559149012496277117484375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-21435100281013152821559149012496277117484375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35174334692505414986441663700787530685650588319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH4)) = N3.frac (35174334692505414986441663700787530685650588319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35174334692505414986441663700787530685650588319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35174334692505414986441663700787530685650588319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH4)) = q11EdgeS004G005082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P01AtanDown ^ 2) 3 2 q11EdgeS004G005082P01AtanH4 q11EdgeS004G005082P01AtanH3 q11EdgeS004G005082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31bac249d73c56dd : q11EdgeS004G005082P01AtanH2 = N3.frac (4652585960924874317840576429684553191043512444300226569976564503879797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanH2_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 2 4 = q11EdgeS004G005082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH2 = N3.frac (4652585960924874317840576429684553191043512444300226569976564503879797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_31bac249d73c56dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P01AtanH3 = N3.frac (35174334692505414986441663700787530685650588319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e8c9bf2acce5800d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-103625551518148140625 : Int) * (35174334692505414986441663700787530685650588319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3644959831794805317096786828319564632824565380985522474927194359375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH3) = N3.frac (-3644959831794805317096786828319564632824565380985522474927194359375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3644959831794805317096786828319564632824565380985522474927194359375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4652585960924874317840576429684553191043512444300226569976564503879797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH3)) = N3.frac (4652585960924874317840576429684553191043512444300226569976564503879797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4652585960924874317840576429684553191043512444300226569976564503879797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4652585960924874317840576429684553191043512444300226569976564503879797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH3)) = q11EdgeS004G005082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P01AtanDown ^ 2) 2 3 q11EdgeS004G005082P01AtanH3 q11EdgeS004G005082P01AtanH2 q11EdgeS004G005082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0c8c7ba8cc52b699 : q11EdgeS004G005082P01AtanH1 = N3.frac (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanH1_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 1 5 = q11EdgeS004G005082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH1 = N3.frac (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0c8c7ba8cc52b699
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P01AtanH2 = N3.frac (4652585960924874317840576429684553191043512444300226569976564503879797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_31bac249d73c56dd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-103625551518148140625 : Int) * (4652585960924874317840576429684553191043512444300226569976564503879797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-96425357237286667108636279156916904565988906647814832844374566060232789880767882810490625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH2) = N3.frac (-96425357237286667108636279156916904565988906647814832844374566060232789880767882810490625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-96425357237286667108636279156916904565988906647814832844374566060232789880767882810490625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH2)) = N3.frac (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH2)) = q11EdgeS004G005082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P01AtanDown ^ 2) 1 4 q11EdgeS004G005082P01AtanH2 q11EdgeS004G005082P01AtanH1 q11EdgeS004G005082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e6295cb906eb9ea : q11EdgeS004G005082P01AtanH0 = N3.frac (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanH0_exact : hsum (-q11EdgeS004G005082P01AtanDown ^ 2) 0 6 = q11EdgeS004G005082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge8 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (-103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P01AtanH0 = N3.frac (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4e6295cb906eb9ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P01AtanH1 = N3.frac (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0c8c7ba8cc52b699
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-103625551518148140625 : Int) * (29313281551091856203392048347253480295614586026904139785714903171493647225452405812712308991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-3037604967538650582004630309370242901340199501407615400945215025140939701398475590485770069964453932737119859375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH1) = N3.frac (-3037604967538650582004630309370242901340199501407615400945215025140939701398475590485770069964453932737119859375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-3037604967538650582004630309370242901340199501407615400945215025140939701398475590485770069964453932737119859375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH1)) = N3.frac (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P01AtanDown ^ 2)) * q11EdgeS004G005082P01AtanH1)) = q11EdgeS004G005082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P01AtanDown ^ 2) 0 5 q11EdgeS004G005082P01AtanH1 q11EdgeS004G005082P01AtanH0 q11EdgeS004G005082P01AtanH1_exact hBridge33
theorem q11EdgeS004G005082P01AtanP0_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9856f4da976f10a9 : q11EdgeS004G005082P01AtanP1 = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanP1_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP1 = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9856f4da976f10a9
  have hBridge2 : q11EdgeS004G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge10 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (103625551518148140625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01AtanP0 * (q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103625551518148140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (103625551518148140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P01AtanP0 * (q11EdgeS004G005082P01AtanDown ^ 2)) = q11EdgeS004G005082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01AtanDown ^ 2) 0 q11EdgeS004G005082P01AtanP0 q11EdgeS004G005082P01AtanP1 q11EdgeS004G005082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4fcf6aeae9cdd891 : q11EdgeS004G005082P01AtanP2 = N3.frac (10738254927440374412259714383144775390625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanP2_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP2 = N3.frac (10738254927440374412259714383144775390625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4fcf6aeae9cdd891
  have hBridge2 : q11EdgeS004G005082P01AtanP1 = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9856f4da976f10a9
  have hBridge3 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge10 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103625551518148140625 : Int) * (103625551518148140625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (10738254927440374412259714383144775390625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01AtanP1 * (q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (10738254927440374412259714383144775390625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10738254927440374412259714383144775390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (10738254927440374412259714383144775390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P01AtanP1 * (q11EdgeS004G005082P01AtanDown ^ 2)) = q11EdgeS004G005082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01AtanDown ^ 2) 1 q11EdgeS004G005082P01AtanP1 q11EdgeS004G005082P01AtanP2 q11EdgeS004G005082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a94a9d15906234a3 : q11EdgeS004G005082P01AtanP3 = N3.frac (1112757589198480642327188350322200674844790068210601806640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanP3_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP3 = N3.frac (1112757589198480642327188350322200674844790068210601806640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a94a9d15906234a3
  have hBridge2 : q11EdgeS004G005082P01AtanP2 = N3.frac (10738254927440374412259714383144775390625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4fcf6aeae9cdd891
  have hBridge3 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge10 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10738254927440374412259714383144775390625 : Int) * (103625551518148140625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1112757589198480642327188350322200674844790068210601806640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01AtanP2 * (q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (1112757589198480642327188350322200674844790068210601806640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1112757589198480642327188350322200674844790068210601806640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1112757589198480642327188350322200674844790068210601806640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P01AtanP2 * (q11EdgeS004G005082P01AtanDown ^ 2)) = q11EdgeS004G005082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01AtanDown ^ 2) 2 q11EdgeS004G005082P01AtanP2 q11EdgeS004G005082P01AtanP3 q11EdgeS004G005082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4df7f53f714604dc : q11EdgeS004G005082P01AtanP4 = N3.frac (115310118886697480733539143979807389066972609626599380566520471632480621337890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanP4_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP4 = N3.frac (115310118886697480733539143979807389066972609626599380566520471632480621337890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4df7f53f714604dc
  have hBridge2 : q11EdgeS004G005082P01AtanP3 = N3.frac (1112757589198480642327188350322200674844790068210601806640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a94a9d15906234a3
  have hBridge3 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge10 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1112757589198480642327188350322200674844790068210601806640625 : Int) * (103625551518148140625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (115310118886697480733539143979807389066972609626599380566520471632480621337890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01AtanP3 * (q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (115310118886697480733539143979807389066972609626599380566520471632480621337890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115310118886697480733539143979807389066972609626599380566520471632480621337890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (115310118886697480733539143979807389066972609626599380566520471632480621337890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P01AtanP3 * (q11EdgeS004G005082P01AtanDown ^ 2)) = q11EdgeS004G005082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01AtanDown ^ 2) 3 q11EdgeS004G005082P01AtanP3 q11EdgeS004G005082P01AtanP4 q11EdgeS004G005082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34a6c64bb3b111b3 : q11EdgeS004G005082P01AtanP5 = N3.frac (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanP5_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP5 = N3.frac (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_34a6c64bb3b111b3
  have hBridge2 : q11EdgeS004G005082P01AtanP4 = N3.frac (115310118886697480733539143979807389066972609626599380566520471632480621337890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4df7f53f714604dc
  have hBridge3 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge10 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115310118886697480733539143979807389066972609626599380566520471632480621337890625 : Int) * (103625551518148140625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01AtanP4 * (q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P01AtanP4 * (q11EdgeS004G005082P01AtanDown ^ 2)) = q11EdgeS004G005082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01AtanDown ^ 2) 4 q11EdgeS004G005082P01AtanP4 q11EdgeS004G005082P01AtanP5 q11EdgeS004G005082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9924c451b4e8fb2e : q11EdgeS004G005082P01AtanP6 = N3.frac (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanP6_exact : (q11EdgeS004G005082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P01AtanP6 = N3.frac (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9924c451b4e8fb2e
  have hBridge2 : q11EdgeS004G005082P01AtanP5 = N3.frac (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_34a6c64bb3b111b3
  have hBridge3 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10179663625 : Int) * (10179663625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103625551518148140625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P01AtanDown ^ 2) = (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanDown) := pow_two q11EdgeS004G005082P01AtanDown
  have hBridge10 : (q11EdgeS004G005082P01AtanDown ^ 2) = N3.frac (103625551518148140625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11949074665257256707714872663930942094727773765152076343290820608015015385329165495932102203369140625 : Int) * (103625551518148140625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P01AtanP5 * (q11EdgeS004G005082P01AtanDown ^ 2)) = N3.frac (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P01AtanP5 * (q11EdgeS004G005082P01AtanDown ^ 2)) = q11EdgeS004G005082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P01AtanDown ^ 2) 5 q11EdgeS004G005082P01AtanP5 q11EdgeS004G005082P01AtanP6 q11EdgeS004G005082P01AtanP5_exact hBridge19
def q11EdgeS004G005082P01AtanSeries : QI := ⟨((4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875 : Rat) / (9009 * 2 ^ 481)), ((4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS004G005082P01AtanShifted : QI := ⟨((8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G005082P01AtanPositive : QI := ⟨((33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G005082P01AtanValue : QI := ⟨((344115764747 : Rat) / 274877906944), ((688231529495 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b0f33154074fe2d5 : q11EdgeS004G005082P01AtanSeries.lo = N3.frac (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e76a7ffebc25f24 : q11EdgeS004G005082P01AtanSeries.hi = N3.frac (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanSeries_exact : atser q11EdgeS004G005082P01AtanRatio = q11EdgeS004G005082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P01AtanRatio q11EdgeS004G005082P01AtanDown q11EdgeS004G005082P01AtanUp q11EdgeS004G005082P01AtanH0 q11EdgeS004G005082P01AtanP6 q11EdgeS004G005082P01AtanSeries
    q11EdgeS004G005082P01AtanDown_exact q11EdgeS004G005082P01AtanUp_exact q11EdgeS004G005082P01AtanH0_exact q11EdgeS004G005082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P01AtanDown = N3.frac (10179663625) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G005082P01AtanUp = N3.frac (81437309001) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P01AtanH0 = N3.frac (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4e6295cb906eb9ea
  have hBridge7 : q11EdgeS004G005082P01AtanP6 = N3.frac (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9924c451b4e8fb2e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (10179663625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10179663625 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (10179663625 : Int) * (1663563365131422170591663264551440570509320159045501231088811091685203615208731343361545877551815730337220961029457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (16934515475910931614490499262403051516962974146514703602007489414524407192458819238414913793482922642816617200579105976401625 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanH0) = N3.frac (16934515475910931614490499262403051516962974146514703602007489414524407192458819238414913793482922642816617200579105976401625) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10179663625 : Int) * (1238229452318814603077741481085452063989717901204967101826780216381898877251624284875227354712566011585295200347900390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) = N3.frac (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) / (13 : Rat)) = N3.frac (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((16934515475910931614490499262403051516962974146514703602007489414524407192458819238414913793482922642816617200579105976401625 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanH0) - ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) / (13 : Rat))) = N3.frac (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((16934515475910931614490499262403051516962974146514703602007489414524407192458819238414913793482922642816617200579105976401625 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (12604759315173508918069298002159201892477303692907547275787745619572445109186699704910989566372480558546158135868608951568603515625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4158491390928121009682850160636604362554366150620150000375676789618338086187551295810268764486684178832081617681900502743151021616954376167062440125 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanH0) + ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) / (13 : Rat))) = N3.frac (4158491390928121009682850160636604362554366150620150000375676789618338086187551295810268764486684178832081617681900502743151021616954376167062440125) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81437309001 : Int) * 137438953472 - (10179663625 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G005082P01AtanUp - q11EdgeS004G005082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((4158491390928121009682850160636604362554366150620150000375676789618338086187551295810268764486684178832081617681900502743151021616954376167062440125 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanH0) + ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P01AtanUp - q11EdgeS004G005082P01AtanDown)) = N3.frac (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082P01AtanSeries.lo = N3.frac (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b0f33154074fe2d5
  have hBridge52 : q11EdgeS004G005082P01AtanSeries.hi = N3.frac (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e76a7ffebc25f24
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanH0) - ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) / (13 : Rat))) = q11EdgeS004G005082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanH0) + ((q11EdgeS004G005082P01AtanDown * q11EdgeS004G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P01AtanUp - q11EdgeS004G005082P01AtanDown)) = q11EdgeS004G005082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b87bfec6845a398 : q11EdgeS004G005082P01AtanShifted.lo = N3.frac (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07c1be0a236fe8c8 : q11EdgeS004G005082P01AtanShifted.hi = N3.frac (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanShifted_exact : atanS q11EdgeS004G005082P01AtanReduced = q11EdgeS004G005082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P01AtanReduced q11EdgeS004G005082P01AtanRatio q11EdgeS004G005082P01AtanIndex q11EdgeS004G005082P01AtanSeries q11EdgeS004G005082P01AtanShifted
    q11EdgeS004G005082P01AtanIndex_exact q11EdgeS004G005082P01AtanRatio_exact q11EdgeS004G005082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P01AtanSeries.lo = N3.frac (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b0f33154074fe2d5
  have hBridge9 : q11EdgeS004G005082P01AtanSeries.hi = N3.frac (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e76a7ffebc25f24
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (4158491390928103539486439330153243918507335157966327026832758419757813844372122568401347431720893172200542625423846357767974707724947502082589783875 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082P01AtanSeries.lo) = N3.frac (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (4158491390979277963332687054987845442126733594760712148957177167782993908097069884455687529262040859893646429886095108658392052843541979495751420093 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082P01AtanSeries.hi) = N3.frac (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P01AtanShifted.lo = N3.frac (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1b87bfec6845a398
  have hBridge21 : q11EdgeS004G005082P01AtanShifted.hi = N3.frac (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07c1be0a236fe8c8
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082P01AtanSeries.lo) = q11EdgeS004G005082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082P01AtanSeries.hi) = q11EdgeS004G005082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d7ce2df6a4cf31b5 : q11EdgeS004G005082P01AtanPositive.lo = N3.frac (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8ff10bb81da9c7b : q11EdgeS004G005082P01AtanPositive.hi = N3.frac (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P01AtanPositive_exact : atanP q11EdgeS004G005082P01AtanMagnitude = q11EdgeS004G005082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P01AtanMagnitude q11EdgeS004G005082P01AtanReduced q11EdgeS004G005082P01AtanShifted q11EdgeS004G005082P01AtanPositive
    q11EdgeS004G005082P01AtanReduced_exact q11EdgeS004G005082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P01AtanMagnitude = N3.frac (198823874409370743167) (65647797545000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt7 : (1 : Int) * 65647797545000000000 < (198823874409370743167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133176076864370743166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P01AtanShifted.lo = N3.frac (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1b87bfec6845a398
  have hBridge24 : q11EdgeS004G005082P01AtanShifted.hi = N3.frac (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07c1be0a236fe8c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8553490285720493953025832962959506774841737765882132354371381252163916445312555606118530466329473685320340610257440614485746333011382715860435148672338189271651041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P01AtanShifted.hi) = N3.frac (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8553490285696092086132664010211308923818318540872590049799096920511153572560695990672725873471513574856359384675201107018889916114331149509583136290985367611944223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P01AtanShifted.lo) = N3.frac (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P01AtanPositive.lo = N3.frac (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7ce2df6a4cf31b5
  have hBridge46 : q11EdgeS004G005082P01AtanPositive.hi = N3.frac (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8ff10bb81da9c7b
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P01AtanShifted.hi) = q11EdgeS004G005082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P01AtanShifted.lo) = q11EdgeS004G005082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P01AtanValue_exact : atanI q11EdgeS004G005082P01AtanArgument = q11EdgeS004G005082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P01AtanArgument q11EdgeS004G005082P01AtanMagnitude q11EdgeS004G005082P01AtanPositive q11EdgeS004G005082P01AtanValue
    q11EdgeS004G005082P01AtanMagnitude_exact q11EdgeS004G005082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P01AtanArgument = N3.frac (198823874409370743167) (65647797545000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65647797545000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65647797544999999999 rfl
  have hInt7 : (0 : Int) * 65647797545000000000 ≤ (198823874409370743167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198823874409370743167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P01AtanPositive.lo = N3.frac (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7ce2df6a4cf31b5
  have hBridge10 : q11EdgeS004G005082P01AtanPositive.hi = N3.frac (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8ff10bb81da9c7b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1376463058988 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6758764537176275034925717764445287625653463981614333509429404730223530337055276912080364037663239610104659751328668403355945488169165062120168536928423523337109504 rfl
  have hInt13 : (33576801733672482646117476882908624707377863716932785040868850031573854189639441397633447338347474880084908683428503042133872254598732813030427497510411522432085279 : Int) * 1099511627776 < ((1376463058988 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20062212377989410630697765362392094927913583773883336757761666827074151466674036434461839562742452650808121794761221376369215885822522867342615463071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P01AtanPositive.lo) = N3.frac (1376463058988) 1099511627776 := root129_rdn_cert (1376463058988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1376463058990 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6767924157941948433140193001616854553179888470722017156477733242335830519070310227859390777103216615443845174480274622304766246223432911673339079050480458705928191 rfl
  have hInt17 : (33576801733696884513144750720232650986729400357576514258208969602004105413727256370865740340224081557281600927012771010905292579226233828279905316761722783739106017 : Int) * 1099511627776 ≤ (1376463058990 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20053052757223737232483290125220528000387159284775653110713338314961851284659003118682812823302475645468936371609615157420395127768255017789444920949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS004G005082P01AtanPositive.hi) = N3.frac (1376463058990) 1099511627776 := root129_rup_cert (1376463058990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P01AtanValue.lo = N3.frac (344115764747) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G005082P01AtanValue.hi = N3.frac (688231529495) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1376463058988 : Int) * 274877906944 = (344115764747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P01AtanPositive.lo) = q11EdgeS004G005082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1376463058990 : Int) * 549755813888 = (688231529495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P01AtanPositive.hi) = q11EdgeS004G005082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P01 : EV := ⟨⟨((148188319987 : Rat) / 1099511627776), ((148188319991 : Rat) / 1099511627776)⟩, ⟨((1451375461175 : Rat) / 2199023255552), ((1451375461177 : Rat) / 2199023255552)⟩, ⟨((344115764747 : Rat) / 274877906944), ((688231529495 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G005082P01AtU_exact : edge q11EdgeS004G005082P01U q11EdgeS004G005082Y = q11EdgeS004G005082P01 := by
  refine q11Edge082_exact q11EdgeS004G005082P01U q11EdgeS004G005082Y q11EdgeS004G005082P01LogArgument q11EdgeS004G005082P01AtanArgument q11EdgeS004G005082P01LogValue q11EdgeS004G005082P01AtanValue q11EdgeS004G005082P01
    q11EdgeS004G005082P01LogArgument_exact q11EdgeS004G005082P01AtanArgument_exact q11EdgeS004G005082P01LogValue_exact q11EdgeS004G005082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P01U = N3.frac (198823874409370743167) (108218060911327602500) := rfl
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
  have hInt17 : 0 < (108218060911327602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108218060911327602499 rfl
  have hInt18 : (0 : Int) * 108218060911327602500 ≤ (198823874409370743167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198823874409370743167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P01LogValue.lo = N3.frac (1451375461175) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082P01LogValue.hi = N3.frac (1451375461177) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1451375461175 : Int) * (2199023255552 : Int) = (1451375461175 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) = N3.frac (1451375461175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1451375461177 : Int) * (2199023255552 : Int) = (1451375461177 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) = N3.frac (1451375461177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P01AtanValue.lo = N3.frac (344115764747) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G005082P01AtanValue.hi = N3.frac (688231529495) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1451375461175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-747647794377 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) - (1 : Rat)) = N3.frac (-747647794377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (198823874409370743167 : Int) * (-747647794377 : Int) * (237974032614752260443948974080000 : Int) = (-148650231171655689709280893771959 : Int) * 108218060911327602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) - (1 : Rat))) = N3.frac (-148650231171655689709280893771959) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (344115764747 : Int) * (92958606490137601735917568 : Int) = (70595131425480950456609375 : Int) * 43287224364531041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.lo) = N3.frac (70595131425480950456609375) (92958606490137601735917568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-148650231171655689709280893771959 : Int) * 92958606490137601735917568 + (70595131425480950456609375 : Int) * 237974032614752260443948974080000) * (237974032614752260443948974080000 : Int) = (32073305277575543459639106228041 : Int) * 237974032614752260443948974080000 * 92958606490137601735917568 := rfl
  have hBridge57 : ((q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.lo)) = N3.frac (32073305277575543459639106228041) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1451375461177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-747647794375 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) - (1 : Rat)) = N3.frac (-747647794375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (108218060911327602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (380758452183603616710318358528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (198823874409370743167 : Int) * (-747647794375 : Int) * (380758452183603616710318358528 : Int) = (-237840369874012867136739443657 : Int) * 108218060911327602500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) - (1 : Rat))) = N3.frac (-237840369874012867136739443657) (380758452183603616710318358528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (688231529495 : Int) * (185917212980275203471835136 : Int) = (141190262851167050280546875 : Int) * 43287224364531041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.hi) = N3.frac (141190262851167050280546875) (185917212980275203471835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (380758452183603616710318358528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (380758452183603616710318358528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-237840369874012867136739443657 : Int) * 185917212980275203471835136 + (141190262851167050280546875 : Int) * 380758452183603616710318358528) * (380758452183603616710318358528 : Int) = (51317288445177251837820556343 : Int) * 380758452183603616710318358528 * 185917212980275203471835136 := rfl
  have hBridge77 : ((q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.hi)) = N3.frac (51317288445177251837820556343) (380758452183603616710318358528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (237974032614752260443948974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (148188319987 : Int) * 237974032614752260443948974080000 ≤ (32073305277575543459639106228041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191975032716150997431730428706816 rfl
  have hInt80 : (32073305277575543459639106228041 : Int) * 1099511627776 < ((148188319987 : Int)+1) * 237974032614752260443948974080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45998999898601263012218545373183 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.lo))) = N3.frac (148188319987) 1099511627776 := root129_rdn_cert (148188319987 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (380758452183603616710318358528 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((148188319991 : Int)-1) * 380758452183603616710318358528 < (51317288445177251837820556343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326389320658399416567042408447 rfl
  have hInt84 : (51317288445177251837820556343 : Int) * 1099511627776 ≤ (148188319991 : Int) * 380758452183603616710318358528 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54369131525204200143275950080 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.hi))) = N3.frac (148188319991) 1099511627776 := root129_rup_cert (148188319991 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P01.g.lo = N3.frac (148188319987) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (148188319987 : Int) * 1099511627776 = (148188319987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.lo))) = q11EdgeS004G005082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P01.g.hi = N3.frac (148188319991) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (148188319991 : Int) * 1099511627776 = (148188319991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P01AtanValue.hi))) = q11EdgeS004G005082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P01.l.lo = N3.frac (1451375461175) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1451375461175 : Int) * 2199023255552 = (1451375461175 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.lo) = q11EdgeS004G005082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P01.l.hi = N3.frac (1451375461177) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1451375461177 : Int) * 2199023255552 = (1451375461177 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P01LogValue.hi) = q11EdgeS004G005082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P01.a.lo = N3.frac (344115764747) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (344115764747 : Int) * 274877906944 = (344115764747 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G005082P01AtanValue.lo = q11EdgeS004G005082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P01.a.hi = N3.frac (688231529495) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (688231529495 : Int) * 549755813888 = (688231529495 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G005082P01AtanValue.hi = q11EdgeS004G005082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P01_exact : edge (q11EdgeS004G005082X - pinnedEdge 1) q11EdgeS004G005082Y = q11EdgeS004G005082P01 := by
  rw [q11EdgeS004G005082P01U_exact]
  exact q11EdgeS004G005082P01AtU_exact

end Li2Lean.P0.Q11Data
end
