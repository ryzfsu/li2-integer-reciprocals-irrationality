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
def q11EdgeS004G005082E0U : Rat := ((478811294502237188209 : Rat) / 216436121822655205000)
def q11EdgeS004G005082E0LogArgument : Rat := ((246498789032945344322887858112082488627681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082E0AtanArgument : Rat := ((478811294502237188209 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082E0U_exact : q11EdgeS004G005082X = q11EdgeS004G005082E0U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082E0U = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478811294502237188209 : Int) * 216436121822655205000 = (478811294502237188209 : Int) * 216436121822655205000 := rfl
  have hBridge6 : q11EdgeS004G005082X = q11EdgeS004G005082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G005082E0LogArgument_exact : q11EdgeS004G005082E0U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082E0LogArgument := by
  have hBridge1 : q11EdgeS004G005082E0U = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478811294502237188209 : Int) * (478811294502237188209 : Int) * (46844594829631244658081196313592025000000 : Int) = (229260255742908112214787858112082488627681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082E0U * q11EdgeS004G005082E0U) = N3.frac (229260255742908112214787858112082488627681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0U ^ 2) = (q11EdgeS004G005082E0U * q11EdgeS004G005082E0U) := pow_two q11EdgeS004G005082E0U
  have hBridge8 : (q11EdgeS004G005082E0U ^ 2) = N3.frac (229260255742908112214787858112082488627681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((229260255742908112214787858112082488627681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (246498789032945344322887858112082488627681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082E0U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (246498789032945344322887858112082488627681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082E0LogArgument = N3.frac (246498789032945344322887858112082488627681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246498789032945344322887858112082488627681 : Int) * 46844594829631244658081196313592025000000 = (246498789032945344322887858112082488627681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082E0U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082E0AtanArgument_exact : q11EdgeS004G005082E0U / q11EdgeS004G005082Y = q11EdgeS004G005082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G005082E0U = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (478811294502237188209 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (478811294502237188209 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082E0U / q11EdgeS004G005082Y) = N3.frac (478811294502237188209) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082E0AtanArgument = N3.frac (478811294502237188209) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (478811294502237188209 : Int) * 131295595090000000000 = (478811294502237188209 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082E0U / q11EdgeS004G005082Y) = q11EdgeS004G005082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082E0LogK : Int := 2
def q11EdgeS004G005082E0LogDown : Rat := ((1446422398145 : Rat) / 1099511627776)
def q11EdgeS004G005082E0LogUp : Rat := ((723211199073 : Rat) / 549755813888)
def q11EdgeS004G005082E0LogY : Rat := ((346910770369 : Rat) / 2545934025921)
theorem q11EdgeS004G005082E0LogK_exact : logRed q11EdgeS004G005082E0LogArgument = q11EdgeS004G005082E0LogK := by
  have hBridge1 : q11EdgeS004G005082E0LogArgument = N3.frac (246498789032945344322887858112082488627681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8370994537872021894491851346241633317279 : Int) * 246498789032945344322887858112082488627681 + (44048625547757704820431492178379608252495 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082E0LogArgument.num = (246498789032945344322887858112082488627681 : Int) ∧ q11EdgeS004G005082E0LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-8370994537872021894491851346241633317279) (44048625547757704820431492178379608252495) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 246498789032945344322887858112082488627681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (246498789032945344322887858112082488627681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 246498789032945344322887858112082488627681 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (246498789032945344322887858112082488627681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (246498789032945344322887858112082488627681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082E0LogArgument / pow2z (2 : Int)) = N3.frac (246498789032945344322887858112082488627681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (246498789032945344322887858112082488627681 : Int) * 3 ≤ (4 : Int) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10017150175263881560635566681224934116957 rfl
  have hBridge42 : (q11EdgeS004G005082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (187378379318524978632324785254368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187378379318524978632324785254368099999999 rfl
  have hInt45 : (2 : Int) * 187378379318524978632324785254368100000000 ≤ (246498789032945344322887858112082488627681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364739608461786075704014003827511265883043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G005082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 246498789032945344322887858112082488627681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G005082E0LogDown_exact : rdn (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK) = q11EdgeS004G005082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G005082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogArgument = N3.frac (246498789032945344322887858112082488627681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246498789032945344322887858112082488627681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (246498789032945344322887858112082488627681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK) = N3.frac (246498789032945344322887858112082488627681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187378379318524978632324785254368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1446422398145 : Int) * 187378379318524978632324785254368100000000 ≤ (246498789032945344322887858112082488627681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2182010647131301776702285619370222067456 rfl
  have hInt18 : (246498789032945344322887858112082488627681 : Int) * 1099511627776 < ((1446422398145 : Int)+1) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185196368671393676855622499634997877932543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK)) = N3.frac (1446422398145) 1099511627776 := root129_rdn_cert (1446422398145 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082E0LogDown = N3.frac (1446422398145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446422398145 : Int) * 1099511627776 = (1446422398145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK)) = q11EdgeS004G005082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082E0LogUp_exact : rup (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK) = q11EdgeS004G005082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G005082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogArgument = N3.frac (246498789032945344322887858112082488627681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246498789032945344322887858112082488627681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (246498789032945344322887858112082488627681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK) = N3.frac (246498789032945344322887858112082488627681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187378379318524978632324785254368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1446422398146 : Int)-1) * 187378379318524978632324785254368100000000 < (246498789032945344322887858112082488627681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182010647131301776702285619370222067455 rfl
  have hInt18 : (246498789032945344322887858112082488627681 : Int) * 1099511627776 ≤ (1446422398146 : Int) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185196368671393676855622499634997877932544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK)) = N3.frac (1446422398146) 1099511627776 := root129_rup_cert (1446422398146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082E0LogUp = N3.frac (723211199073) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446422398146 : Int) * 549755813888 = (723211199073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082E0LogArgument / pow2z q11EdgeS004G005082E0LogK)) = q11EdgeS004G005082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082E0LogY_exact : logCoordinate q11EdgeS004G005082E0LogDown = q11EdgeS004G005082E0LogY := by
  have hBridge1 : q11EdgeS004G005082E0LogDown = N3.frac (1446422398145) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1446422398145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (346910770369 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082E0LogDown - (1 : Rat)) = N3.frac (346910770369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1446422398145 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2545934025921 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082E0LogDown + (1 : Rat)) = N3.frac (2545934025921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346910770369 : Int) * 1099511627776 * (2545934025921 : Int) = (346910770369 : Int) * 1099511627776 * (2545934025921 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082E0LogDown - (1 : Rat)) / (q11EdgeS004G005082E0LogDown + (1 : Rat))) = N3.frac (346910770369) (2545934025921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082E0LogDown = ((q11EdgeS004G005082E0LogDown - (1 : Rat)) / (q11EdgeS004G005082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082E0LogDown = N3.frac (346910770369) (2545934025921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt23 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346910770369 : Int) * 2545934025921 = (346910770369 : Int) * 2545934025921 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082E0LogDown = q11EdgeS004G005082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082E0LogH0 : Rat := ((1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564 : Rat) / 1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795)
def q11EdgeS004G005082E0LogH1 : Rat := ((76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129 : Rat) / 226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995)
def q11EdgeS004G005082E0LogH2 : Rat := ((7083656272014071374948830394161685426136225027217187851753401261401527278624 : Rat) / 34948001607116993758869370536660227438507759410849379642707772922016262145195)
def q11EdgeS004G005082E0LogH3 : Rat := ((156307819949140177233775163241818958409704609054397 : Rat) / 1078345801930972308634665861867242049258720908948079)
def q11EdgeS004G005082E0LogH4 : Rat := ((2680840905598057019794300 : Rat) / 23766526902588474032960217)
def q11EdgeS004G005082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082E0LogP1 : Rat := ((120347082598013048396161 : Rat) / 6481780064342311099898241)
def q11EdgeS004G005082E0LogP2 : Rat := ((14483420289852975102425118756473198374399537921 : Rat) / 42013472802505414622129838774048391529560554894081)
def q11EdgeS004G005082E0LogP3 : Rat := ((1743037377924674081333301544162819964438472452807188105129288550321281 : Rat) / 272322090445067483835345744441508265754605917487138023189930698093633211521)
def q11EdgeS004G005082E0LogP4 : Rat := ((209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241 : Rat) / 1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561)
def q11EdgeS004G005082E0LogP5 : Rat := ((25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801 : Rat) / 11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201)
def q11EdgeS004G005082E0LogP6 : Rat := ((3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961 : Rat) / 74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441)
theorem q11EdgeS004G005082E0LogH6_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 6 0 = q11EdgeS004G005082E0LogH6 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082E0LogH5_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 5 1 = q11EdgeS004G005082E0LogH5 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120347082598013048396161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6481780064342311099898241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH6)) = q11EdgeS004G005082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 5 0 q11EdgeS004G005082E0LogH6 q11EdgeS004G005082E0LogH5 q11EdgeS004G005082E0LogH6_exact hBridge32
theorem q11EdgeS004G005082E0LogH4_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 4 2 = q11EdgeS004G005082E0LogH4 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH4 = N3.frac (2680840905598057019794300) (23766526902588474032960217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71299580707765422098880651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120347082598013048396161 : Int) * (1 : Int) * (71299580707765422098880651 : Int) = (120347082598013048396161 : Int) * 6481780064342311099898241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH5) = N3.frac (120347082598013048396161) (71299580707765422098880651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71299580707765422098880651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23766526902588474032960217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71299580707765422098880651 + (120347082598013048396161 : Int) * 9) * (23766526902588474032960217 : Int) = (2680840905598057019794300 : Int) * 9 * 71299580707765422098880651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH5)) = N3.frac (2680840905598057019794300) (23766526902588474032960217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23766526902588474032960217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23766526902588474032960217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2680840905598057019794300 : Int) * 23766526902588474032960217 = (2680840905598057019794300 : Int) * 23766526902588474032960217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH5)) = q11EdgeS004G005082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 4 1 q11EdgeS004G005082E0LogH5 q11EdgeS004G005082E0LogH4 q11EdgeS004G005082E0LogH5_exact hBridge32
theorem q11EdgeS004G005082E0LogH3_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 3 3 = q11EdgeS004G005082E0LogH3 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH3 = N3.frac (156307819949140177233775163241818958409704609054397) (1078345801930972308634665861867242049258720908948079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E0LogH4 = N3.frac (2680840905598057019794300) (23766526902588474032960217) := rfl
  have hInt19 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23766526902588474032960217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154049400275853186947809408838177435608388701278297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120347082598013048396161 : Int) * (2680840905598057019794300 : Int) * (154049400275853186947809408838177435608388701278297 : Int) = (322631381898141469423679200520217543045129682300 : Int) * 6481780064342311099898241 * 23766526902588474032960217 := rfl
  have hBridge23 : ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH4) = N3.frac (322631381898141469423679200520217543045129682300) (154049400275853186947809408838177435608388701278297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154049400275853186947809408838177435608388701278297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1078345801930972308634665861867242049258720908948079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154049400275853186947809408838177435608388701278297 + (322631381898141469423679200520217543045129682300 : Int) * 7) * (1078345801930972308634665861867242049258720908948079 : Int) = (156307819949140177233775163241818958409704609054397 : Int) * 7 * 154049400275853186947809408838177435608388701278297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH4)) = N3.frac (156307819949140177233775163241818958409704609054397) (1078345801930972308634665861867242049258720908948079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1078345801930972308634665861867242049258720908948079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1078345801930972308634665861867242049258720908948079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156307819949140177233775163241818958409704609054397 : Int) * 1078345801930972308634665861867242049258720908948079 = (156307819949140177233775163241818958409704609054397 : Int) * 1078345801930972308634665861867242049258720908948079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH4)) = q11EdgeS004G005082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 3 2 q11EdgeS004G005082E0LogH4 q11EdgeS004G005082E0LogH3 q11EdgeS004G005082E0LogH4_exact hBridge32
theorem q11EdgeS004G005082E0LogH2_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 2 4 = q11EdgeS004G005082E0LogH2 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH2 = N3.frac (7083656272014071374948830394161685426136225027217187851753401261401527278624) (34948001607116993758869370536660227438507759410849379642707772922016262145195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E0LogH3 = N3.frac (156307819949140177233775163241818958409704609054397) (1078345801930972308634665861867242049258720908948079) := rfl
  have hInt19 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1078345801930972308634665861867242049258720908948079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6989600321423398751773874107332045487701551882169875928541554584403252429039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120347082598013048396161 : Int) * (156307819949140177233775163241818958409704609054397 : Int) * (6989600321423398751773874107332045487701551882169875928541554584403252429039 : Int) = (18811190118134524634991257365927987686934629009462384642369335399654969917 : Int) * 6481780064342311099898241 * 1078345801930972308634665861867242049258720908948079 := rfl
  have hBridge23 : ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH3) = N3.frac (18811190118134524634991257365927987686934629009462384642369335399654969917) (6989600321423398751773874107332045487701551882169875928541554584403252429039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6989600321423398751773874107332045487701551882169875928541554584403252429039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34948001607116993758869370536660227438507759410849379642707772922016262145195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6989600321423398751773874107332045487701551882169875928541554584403252429039 + (18811190118134524634991257365927987686934629009462384642369335399654969917 : Int) * 5) * (34948001607116993758869370536660227438507759410849379642707772922016262145195 : Int) = (7083656272014071374948830394161685426136225027217187851753401261401527278624 : Int) * 5 * 6989600321423398751773874107332045487701551882169875928541554584403252429039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH3)) = N3.frac (7083656272014071374948830394161685426136225027217187851753401261401527278624) (34948001607116993758869370536660227438507759410849379642707772922016262145195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34948001607116993758869370536660227438507759410849379642707772922016262145195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34948001607116993758869370536660227438507759410849379642707772922016262145195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7083656272014071374948830394161685426136225027217187851753401261401527278624 : Int) * 34948001607116993758869370536660227438507759410849379642707772922016262145195 = (7083656272014071374948830394161685426136225027217187851753401261401527278624 : Int) * 34948001607116993758869370536660227438507759410849379642707772922016262145195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH3)) = q11EdgeS004G005082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 2 3 q11EdgeS004G005082E0LogH3 q11EdgeS004G005082E0LogH2 q11EdgeS004G005082E0LogH3_exact hBridge32
theorem q11EdgeS004G005082E0LogH1_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 1 5 = q11EdgeS004G005082E0LogH1 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH1 = N3.frac (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129) (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E0LogH2 = N3.frac (7083656272014071374948830394161685426136225027217187851753401261401527278624) (34948001607116993758869370536660227438507759410849379642707772922016262145195) := rfl
  have hInt19 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34948001607116993758869370536660227438507759410849379642707772922016262145195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120347082598013048396161 : Int) * (7083656272014071374948830394161685426136225027217187851753401261401527278624 : Int) * (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) = (852497366464010633932539911450336115256195720803349390047956933607805027562050652031173934178962464 : Int) * 6481780064342311099898241 * 34948001607116993758869370536660227438507759410849379642707772922016262145195 := rfl
  have hBridge23 : ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH2) = N3.frac (852497366464010633932539911450336115256195720803349390047956933607805027562050652031173934178962464) (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 + (852497366464010633932539911450336115256195720803349390047956933607805027562050652031173934178962464 : Int) * 3) * (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) = (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129 : Int) * 3 * 226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH2)) = N3.frac (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129) (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129 : Int) * 226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 = (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129 : Int) * 226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH2)) = q11EdgeS004G005082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 1 4 q11EdgeS004G005082E0LogH2 q11EdgeS004G005082E0LogH1 q11EdgeS004G005082E0LogH2_exact hBridge32
theorem q11EdgeS004G005082E0LogH0_exact : hsum (q11EdgeS004G005082E0LogY ^ 2) 0 6 = q11EdgeS004G005082E0LogH0 := by
  have hBridge1 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt2 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge6 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge8 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E0LogH0 = N3.frac (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564) (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E0LogH1 = N3.frac (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129) (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995) := rfl
  have hInt19 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120347082598013048396161 : Int) * (76360917401668670477675747041952447505065644175082569281187549431503910814544092332204043049134663129 : Int) * (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) = (9189813633798671416507161615894060249334299122372709191332642638371275762307486372979027407741109836782659136614744471847769 : Int) * 6481780064342311099898241 * 226525260105613979531229621391506334169428345362837659673418777493688317360946125040518607344867101995 := rfl
  have hBridge23 : ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH1) = N3.frac (9189813633798671416507161615894060249334299122372709191332642638371275762307486372979027407741109836782659136614744471847769) (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 + (9189813633798671416507161615894060249334299122372709191332642638371275762307486372979027407741109836782659136614744471847769 : Int) * 1) * (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) = (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564 : Int) * 1 * 1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH1)) = N3.frac (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564) (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564 : Int) * 1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 = (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564 : Int) * 1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082E0LogY ^ 2) * q11EdgeS004G005082E0LogH1)) = q11EdgeS004G005082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 0 5 q11EdgeS004G005082E0LogH1 q11EdgeS004G005082E0LogH0 q11EdgeS004G005082E0LogH1_exact hBridge32
theorem q11EdgeS004G005082E0LogP0_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082E0LogP0 := by
  have hBridge1 : q11EdgeS004G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082E0LogP1_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082E0LogP1 := by
  have hBridge1 : q11EdgeS004G005082E0LogP1 = N3.frac (120347082598013048396161) (6481780064342311099898241) := rfl
  have hBridge2 : q11EdgeS004G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt4 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge8 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge10 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120347082598013048396161 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 1 * 6481780064342311099898241 := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogP0 * (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120347082598013048396161 : Int) * 6481780064342311099898241 = (120347082598013048396161 : Int) * 6481780064342311099898241 := rfl
  have hBridge19 : (q11EdgeS004G005082E0LogP0 * (q11EdgeS004G005082E0LogY ^ 2)) = q11EdgeS004G005082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 0 q11EdgeS004G005082E0LogP0 q11EdgeS004G005082E0LogP1 q11EdgeS004G005082E0LogP0_exact hBridge19
theorem q11EdgeS004G005082E0LogP2_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082E0LogP2 := by
  have hBridge1 : q11EdgeS004G005082E0LogP2 = N3.frac (14483420289852975102425118756473198374399537921) (42013472802505414622129838774048391529560554894081) := rfl
  have hBridge2 : q11EdgeS004G005082E0LogP1 = N3.frac (120347082598013048396161) (6481780064342311099898241) := rfl
  have hBridge3 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt4 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge8 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge10 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge9.trans hBridge8
  have hInt11 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42013472802505414622129838774048391529560554894081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120347082598013048396161 : Int) * (120347082598013048396161 : Int) * (42013472802505414622129838774048391529560554894081 : Int) = (14483420289852975102425118756473198374399537921 : Int) * 6481780064342311099898241 * 6481780064342311099898241 := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogP1 * (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (14483420289852975102425118756473198374399537921) (42013472802505414622129838774048391529560554894081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42013472802505414622129838774048391529560554894081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42013472802505414622129838774048391529560554894081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14483420289852975102425118756473198374399537921 : Int) * 42013472802505414622129838774048391529560554894081 = (14483420289852975102425118756473198374399537921 : Int) * 42013472802505414622129838774048391529560554894081 := rfl
  have hBridge19 : (q11EdgeS004G005082E0LogP1 * (q11EdgeS004G005082E0LogY ^ 2)) = q11EdgeS004G005082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 1 q11EdgeS004G005082E0LogP1 q11EdgeS004G005082E0LogP2 q11EdgeS004G005082E0LogP1_exact hBridge19
theorem q11EdgeS004G005082E0LogP3_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082E0LogP3 := by
  have hBridge1 : q11EdgeS004G005082E0LogP3 = N3.frac (1743037377924674081333301544162819964438472452807188105129288550321281) (272322090445067483835345744441508265754605917487138023189930698093633211521) := rfl
  have hBridge2 : q11EdgeS004G005082E0LogP2 = N3.frac (14483420289852975102425118756473198374399537921) (42013472802505414622129838774048391529560554894081) := rfl
  have hBridge3 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt4 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge8 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge10 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge9.trans hBridge8
  have hInt11 : (42013472802505414622129838774048391529560554894081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272322090445067483835345744441508265754605917487138023189930698093633211521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14483420289852975102425118756473198374399537921 : Int) * (120347082598013048396161 : Int) * (272322090445067483835345744441508265754605917487138023189930698093633211521 : Int) = (1743037377924674081333301544162819964438472452807188105129288550321281 : Int) * 42013472802505414622129838774048391529560554894081 * 6481780064342311099898241 := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogP2 * (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (1743037377924674081333301544162819964438472452807188105129288550321281) (272322090445067483835345744441508265754605917487138023189930698093633211521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272322090445067483835345744441508265754605917487138023189930698093633211521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272322090445067483835345744441508265754605917487138023189930698093633211521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1743037377924674081333301544162819964438472452807188105129288550321281 : Int) * 272322090445067483835345744441508265754605917487138023189930698093633211521 = (1743037377924674081333301544162819964438472452807188105129288550321281 : Int) * 272322090445067483835345744441508265754605917487138023189930698093633211521 := rfl
  have hBridge19 : (q11EdgeS004G005082E0LogP2 * (q11EdgeS004G005082E0LogY ^ 2)) = q11EdgeS004G005082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 2 q11EdgeS004G005082E0LogP2 q11EdgeS004G005082E0LogP3 q11EdgeS004G005082E0LogP2_exact hBridge19
theorem q11EdgeS004G005082E0LogP4_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082E0LogP4 := by
  have hBridge1 : q11EdgeS004G005082E0LogP4 = N3.frac (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241) (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561) := rfl
  have hBridge2 : q11EdgeS004G005082E0LogP3 = N3.frac (1743037377924674081333301544162819964438472452807188105129288550321281) (272322090445067483835345744441508265754605917487138023189930698093633211521) := rfl
  have hBridge3 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt4 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge8 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge10 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge9.trans hBridge8
  have hInt11 : (272322090445067483835345744441508265754605917487138023189930698093633211521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1743037377924674081333301544162819964438472452807188105129288550321281 : Int) * (120347082598013048396161 : Int) * (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 : Int) = (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241 : Int) * 272322090445067483835345744441508265754605917487138023189930698093633211521 * 6481780064342311099898241 := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogP3 * (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241) (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241 : Int) * 1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 = (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241 : Int) * 1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 := rfl
  have hBridge19 : (q11EdgeS004G005082E0LogP3 * (q11EdgeS004G005082E0LogY ^ 2)) = q11EdgeS004G005082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 3 q11EdgeS004G005082E0LogP3 q11EdgeS004G005082E0LogP4 q11EdgeS004G005082E0LogP3_exact hBridge19
theorem q11EdgeS004G005082E0LogP5_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082E0LogP5 := by
  have hBridge1 : q11EdgeS004G005082E0LogP5 = N3.frac (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801) (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201) := rfl
  have hBridge2 : q11EdgeS004G005082E0LogP4 = N3.frac (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241) (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561) := rfl
  have hBridge3 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt4 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge8 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge10 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge9.trans hBridge8
  have hInt11 : (1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209769463292524837330679202726833884674510576478917236976591510201435057817296711458317002241 : Int) * (120347082598013048396161 : Int) * (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 : Int) = (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801 : Int) * 1765131896926862178165425621232516889631909184645488257195470993457311563851528247068976161128834561 * 6481780064342311099898241 := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogP4 * (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801) (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801 : Int) * 11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 = (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801 : Int) * 11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 := rfl
  have hBridge19 : (q11EdgeS004G005082E0LogP4 * (q11EdgeS004G005082E0LogY ^ 2)) = q11EdgeS004G005082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 4 q11EdgeS004G005082E0LogP4 q11EdgeS004G005082E0LogP5 q11EdgeS004G005082E0LogP4_exact hBridge19
theorem q11EdgeS004G005082E0LogP6_exact : (q11EdgeS004G005082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082E0LogP6 := by
  have hBridge1 : q11EdgeS004G005082E0LogP6 = N3.frac (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961) (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441) := rfl
  have hBridge2 : q11EdgeS004G005082E0LogP5 = N3.frac (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801) (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201) := rfl
  have hBridge3 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hInt4 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge8 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge10 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge9.trans hBridge8
  have hInt11 : (11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25245142925406352789261285061514487133944914052725320324568479671290066605179690524492963330214568730401562492796801 : Int) * (120347082598013048396161 : Int) * (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 : Int) = (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961 : Int) * 11441196740435262373610774640836565341743747917761098434959755185119200880834010039426070417605416935740288559113618023907201 * 6481780064342311099898241 := rfl
  have hBridge15 : (q11EdgeS004G005082E0LogP5 * (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961) (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961 : Int) * 74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 = (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961 : Int) * 74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 := rfl
  have hBridge19 : (q11EdgeS004G005082E0LogP5 * (q11EdgeS004G005082E0LogY ^ 2)) = q11EdgeS004G005082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0LogY ^ 2) 5 q11EdgeS004G005082E0LogP5 q11EdgeS004G005082E0LogP6 q11EdgeS004G005082E0LogP5_exact hBridge19
def q11EdgeS004G005082E0LogPositive : QI := ⟨((1825762643125 : Rat) / 1099511627776), ((114110165197 : Rat) / 68719476736)⟩
theorem q11EdgeS004G005082E0LogPositive_exact : logPos q11EdgeS004G005082E0LogArgument q11EdgeS004G005082E0LogK = q11EdgeS004G005082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082E0LogArgument q11EdgeS004G005082E0LogK q11EdgeS004G005082E0LogDown q11EdgeS004G005082E0LogUp q11EdgeS004G005082E0LogY q11EdgeS004G005082E0LogH0 q11EdgeS004G005082E0LogP6 q11EdgeS004G005082E0LogPositive
    q11EdgeS004G005082E0LogDown_exact q11EdgeS004G005082E0LogUp_exact q11EdgeS004G005082E0LogY_exact q11EdgeS004G005082E0LogH0_exact q11EdgeS004G005082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E0LogDown = N3.frac (1446422398145) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082E0LogUp = N3.frac (723211199073) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082E0LogY = N3.frac (346910770369) (2545934025921) := rfl
  have hBridge7 : q11EdgeS004G005082E0LogH0 = N3.frac (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564) (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795) := rfl
  have hBridge8 : q11EdgeS004G005082E0LogP6 = N3.frac (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961) (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1446422398145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446422398144 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2545934025921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2545934025920 rfl
  have hInt15 : (0 : Int) * 2545934025921 ≤ (346910770369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346910770369 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G005082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (346910770369 : Int) * (1477476728656324009363223240523253279106448615235047008344501224728668722136005441432658064333769616590119690889529057539938564 : Int) * (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) = (512552590140435340331866543506846373712923461066903427672719691215686459395996450879779320133388380433044184880402676226790615222171610116 : Int) * 2545934025921 * 1468286915022525337946716078907359218857114316112674299153168582090297446373697955059679036926028506753337031752914313068090795 := rfl
  have hBridge21 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0) = N3.frac (512552590140435340331866543506846373712923461066903427672719691215686459395996450879779320133388380433044184880402676226790615222171610116) (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (512552590140435340331866543506846373712923461066903427672719691215686459395996450879779320133388380433044184880402676226790615222171610116 : Int) * (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) = (1025105180280870680663733087013692747425846922133806855345439382431372918791992901759558640266776760866088369760805352453581230444343220232 : Int) * 1 * 3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) = N3.frac (1025105180280870680663733087013692747425846922133806855345439382431372918791992901759558640266776760866088369760805352453581230444343220232) (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (188804738531471306808598624444980621028495066794379354764185535508798647058178442864408619565652037989823932478312158177881272175668162968980908085651314519924161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (346910770369 : Int) * (3038179300842523100469187329264807902676499453368109502816162047729340129574606138030241060947672814119774320582803432369188409368321480961 : Int) * (188804738531471306808598624444980621028495066794379354764185535508798647058178442864408619565652037989823932478312158177881272175668162968980908085651314519924161 : Int) = (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * 2545934025921 * 74159320944371514976250203165360572889628583035662689565704750899342166370506913523484471366269139618215383601676712687296372415097521615736327133441 := rfl
  have hBridge31 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) = N3.frac (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609) (188804738531471306808598624444980621028495066794379354764185535508798647058178442864408619565652037989823932478312158177881272175668162968980908085651314519924161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2545934025921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (346910770369 : Int) * (346910770369 : Int) * (6481780064342311099898241 : Int) = (120347082598013048396161 : Int) * 2545934025921 * 2545934025921 := rfl
  have hBridge36 : (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) = N3.frac (120347082598013048396161) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G005082E0LogY ^ 2) = (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogY) := pow_two q11EdgeS004G005082E0LogY
  have hBridge38 : (q11EdgeS004G005082E0LogY ^ 2) = N3.frac (120347082598013048396161) (6481780064342311099898241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6481780064342311099898241 - (120347082598013048396161 : Int) * 1) * (6481780064342311099898241 : Int) = (6361432981744298051502080 : Int) * 1 * 6481780064342311099898241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2)) = N3.frac (6361432981744298051502080) (6481780064342311099898241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (188804738531471306808598624444980621028495066794379354764185535508798647058178442864408619565652037989823932478312158177881272175668162968980908085651314519924161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6481780064342311099898241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (185299204675433446183033898557521148769465214270798906171495586419697124309323218550861742937054355268822230986739154005493304072548450913158823002553089450311680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6361432981744298051502080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * 6481780064342311099898241 * (185299204675433446183033898557521148769465214270798906171495586419697124309323218550861742937054355268822230986739154005493304072548450913158823002553089450311680 : Int) = (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * 188804738531471306808598624444980621028495066794379354764185535508798647058178442864408619565652037989823932478312158177881272175668162968980908085651314519924161 * (6361432981744298051502080 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))) = N3.frac (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609) (185299204675433446183033898557521148769465214270798906171495586419697124309323218550861742937054355268822230986739154005493304072548450913158823002553089450311680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (185299204675433446183033898557521148769465214270798906171495586419697124309323218550861742937054355268822230986739154005493304072548450913158823002553089450311680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * (92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 : Int) = (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * 1 * 185299204675433446183033898557521148769465214270798906171495586419697124309323218550861742937054355268822230986739154005493304072548450913158823002553089450311680 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2)))) = N3.frac (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609) (92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G005082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G005082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G005082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((723211199073 : Int) * 1099511627776 - (1446422398145 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G005082E0LogUp - q11EdgeS004G005082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1446422398145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1446422398145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1446422398145 : Int) = (1 : Int) * 1099511627776 * (1446422398145 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G005082E0LogUp - q11EdgeS004G005082E0LogDown) / q11EdgeS004G005082E0LogDown) = N3.frac (1) (1446422398145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1025105180280870680663733087013692747425846922133806855345439382431372918791992901759558640266776760866088369760805352453581230444343220232 : Int) * 92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 - (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * 3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195) * (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 : Int) = (391268274199508675102949652872702998897449775786202073152122950504521724878855682682858079754649831399494907627588214942392298935972653367579151333014907973517975 : Int) * 3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 * 92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) = N3.frac (391268274199508675102949652872702998897449775786202073152122950504521724878855682682858079754649831399494907627588214942392298935972653367579151333014907973517975) (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G005082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((391268274199508675102949652872702998897449775786202073152122950504521724878855682682858079754649831399494907627588214942392298935972653367579151333014907973517975 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936) * (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 : Int) = (1129740925752388659307400582038719340968821559900450931164607920248249933498398483880778411761041821993376179678649310178935122564188912733315436487169710850157264995961838918787 : Int) * 1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogK : Rat) * L2.lo)) = N3.frac (1129740925752388659307400582038719340968821559900450931164607920248249933498398483880778411761041821993376179678649310178935122564188912733315436487169710850157264995961838918787) (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7134019380004187678046805094464564227624410749425757887602580077158339285908943914208177103076592677849655892989457429211492206793115360156614685598293943836999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1025105180280870680663733087013692747425846922133806855345439382431372918791992901759558640266776760866088369760805352453581230444343220232 : Int) * 92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 + (1053977121774429499537444161742628167918303602360138259359104350961725931554752895603826874672133057144049050189803911776892541913270141624631476444609 : Int) * 3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195) * (7134019380004187678046805094464564227624410749425757887602580077158339285908943914208177103076592677849655892989457429211492206793115360156614685598293943836999680 : Int) = (1956341371159855852268010407292281395395613616790429120524076044463910694442384206873722344696238495696983028938124628441191297093504718292539358475267787240059661 : Int) * 3738161616770423148038913938553756166859426791273265517096853609224762155198574436969533582299171776472135286152073348793988579115511497195 * 92649602337716723091516949278760574384732607135399453085747793209848562154661609275430871468527177634411115493369577002746652036274225456579411501276544725155840 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) = N3.frac (1956341371159855852268010407292281395395613616790429120524076044463910694442384206873722344696238495696983028938124628441191297093504718292539358475267787240059661) (7134019380004187678046805094464564227624410749425757887602580077158339285908943914208177103076592677849655892989457429211492206793115360156614685598293943836999680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7134019380004187678046805094464564227624410749425757887602580077158339285908943914208177103076592677849655892989457429211492206793115360156614685598293943836999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1446422398145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1956341371159855852268010407292281395395613616790429120524076044463910694442384206873722344696238495696983028938124628441191297093504718292539358475267787240059661 : Int) * 1446422398145 + (1 : Int) * 7134019380004187678046805094464564227624410749425757887602580077158339285908943914208177103076592677849655892989457429211492206793115360156614685598293943836999680) * (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 : Int) = (391268274232957606972996884303798497435947623122798449692905570355262349737211249097954587303977397038978987904560649309162312311311301847893515552160369601953129 : Int) * 7134019380004187678046805094464564227624410749425757887602580077158339285908943914208177103076592677849655892989457429211492206793115360156614685598293943836999680 * 1446422398145 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogUp - q11EdgeS004G005082E0LogDown) / q11EdgeS004G005082E0LogDown)) = N3.frac (391268274232957606972996884303798497435947623122798449692905570355262349737211249097954587303977397038978987904560649309162312311311301847893515552160369601953129) (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G005082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((391268274232957606972996884303798497435947623122798449692905570355262349737211249097954587303977397038978987904560649309162312311311301847893515552160369601953129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936) * (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 : Int) = (1129740925768338352926604549697285421829778023415914856636787516267284761690821636063338304064361344472036453763791003026144040054449242672203490906621761904395488965535488123773 : Int) * 1426803876000837535609361018892912845524882149885151577520516015431667857181788782841635420615318535569931178597891485842298441358623072031322937119658788767399936 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogUp - q11EdgeS004G005082E0LogDown) / q11EdgeS004G005082E0LogDown)) + ((q11EdgeS004G005082E0LogK : Rat) * L2.hi)) = N3.frac (1129740925768338352926604549697285421829778023415914856636787516267284761690821636063338304064361344472036453763791003026144040054449242672203490906621761904395488965535488123773) (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1825762643125 : Int) * 680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 ≤ (1129740925752388659307400582038719340968821559900450931164607920248249933498398483880778411761041821993376179678649310178935122564188912733315436487169710850157264995961838918787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223333619671172503292252890217290843460914672023216698020214030751564192429120105919082679551762526966887165829865133007123790386655133372635396876669341302187576373802237427712 rfl
  have hInt114 : (1129740925752388659307400582038719340968821559900450931164607920248249933498398483880778411761041821993376179678649310178935122564188912733315436487169710850157264995961838918787 : Int) * 1099511627776 < ((1825762643125 : Int)+1) * 680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457019485874270810120108740648241481103486072360190693299306926924211267423951480137452765001287769611487305165986138547011742640337221988980230946043933065812423626197762572287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogK : Rat) * L2.lo))) = N3.frac (1825762643125) 1099511627776 := root129_rdn_cert (1825762643125 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1825762643152 : Int)-1) * 680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 < (1129740925768338352926604549697285421829778023415914856636787516267284761690821636063338304064361344472036453763791003026144040054449242672203490906621761904395488965535488123773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71026469269081528198501445204531128942591361777561545215742557469078042284653173483263209923234998989602837976625000658611928790485212144024406113450708199370910464367392718847 rfl
  have hInt118 : (1129740925768338352926604549697285421829778023415914856636787516267284761690821636063338304064361344472036453763791003026144040054449242672203490906621761904395488965535488123773 : Int) * 1099511627776 ≤ (1825762643152 : Int) * 680353105545443313412361630865532324564400744383407391319520957675775459853071586056535444553050296578374470995851271554135533026992355361615627822713274368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 609326636276361785213860185661001195621809382605845846103778400206697417568418412573272234629815297588771633019226270895523604236507143217591221709262566168629089535632607281152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogUp - q11EdgeS004G005082E0LogDown) / q11EdgeS004G005082E0LogDown)) + ((q11EdgeS004G005082E0LogK : Rat) * L2.hi))) = N3.frac (1825762643152) 1099511627776 := root129_rup_cert (1825762643152 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G005082E0LogPositive.lo = N3.frac (1825762643125) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G005082E0LogPositive.hi = N3.frac (114110165197) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1825762643125 : Int) * 1099511627776 = (1825762643125 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogK : Rat) * L2.lo))) = q11EdgeS004G005082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1825762643152 : Int) * 68719476736 = (114110165197 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082E0LogY * q11EdgeS004G005082E0LogP6) / ((1 : Rat) - (q11EdgeS004G005082E0LogY ^ 2))))) + ((q11EdgeS004G005082E0LogUp - q11EdgeS004G005082E0LogDown) / q11EdgeS004G005082E0LogDown)) + ((q11EdgeS004G005082E0LogK : Rat) * L2.hi))) = q11EdgeS004G005082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G005082E0LogValue : QI := ⟨((1825762643125 : Rat) / 1099511627776), ((114110165197 : Rat) / 68719476736)⟩
theorem q11EdgeS004G005082E0LogValue_exact : logI q11EdgeS004G005082E0LogArgument = q11EdgeS004G005082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082E0LogArgument q11EdgeS004G005082E0LogK q11EdgeS004G005082E0LogPositive q11EdgeS004G005082E0LogValue q11EdgeS004G005082E0LogK_exact q11EdgeS004G005082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E0LogArgument = N3.frac (246498789032945344322887858112082488627681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (246498789032945344322887858112082488627681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246498789032945344322887858112082488627680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082E0LogPositive.lo = N3.frac (1825762643125) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082E0LogPositive.hi = N3.frac (114110165197) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G005082E0LogValue.lo = N3.frac (1825762643125) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082E0LogValue.hi = N3.frac (114110165197) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1825762643125 : Int) * 1099511627776 = (1825762643125 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082E0LogPositive.lo = q11EdgeS004G005082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114110165197 : Int) * 68719476736 = (114110165197 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G005082E0LogPositive.hi = q11EdgeS004G005082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082E0AtanMagnitude : Rat := ((478811294502237188209 : Rat) / 131295595090000000000)
def q11EdgeS004G005082E0AtanReduced : Rat := ((131295595090000000000 : Rat) / 478811294502237188209)
def q11EdgeS004G005082E0AtanRatio : Rat := ((46371085857762811791 : Rat) / 2046540773098948752836)
def q11EdgeS004G005082E0AtanDown : Rat := ((24913038021 : Rat) / 1099511627776)
def q11EdgeS004G005082E0AtanUp : Rat := ((12456519011 : Rat) / 549755813888)
def q11EdgeS004G005082E0AtanIndex : Nat := 1
theorem q11EdgeS004G005082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082E0AtanArgument = q11EdgeS004G005082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082E0AtanArgument = N3.frac (478811294502237188209) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (478811294502237188209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478811294502237188209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082E0AtanMagnitude = N3.frac (478811294502237188209) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (478811294502237188209 : Int) * 131295595090000000000 = (478811294502237188209 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082E0AtanArgument = q11EdgeS004G005082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082E0AtanMagnitude = q11EdgeS004G005082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G005082E0AtanMagnitude = N3.frac (478811294502237188209) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (478811294502237188209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347515699412237188208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (478811294502237188209 : Int) = (131295595090000000000 : Int) * 1 * (478811294502237188209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082E0AtanMagnitude) = N3.frac (131295595090000000000) (478811294502237188209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082E0AtanReduced = N3.frac (131295595090000000000) (478811294502237188209) := rfl
  have hInt14 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 478811294502237188209 = (131295595090000000000 : Int) * 478811294502237188209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082E0AtanMagnitude) = q11EdgeS004G005082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082E0AtanIndex_exact : atIdx q11EdgeS004G005082E0AtanReduced = q11EdgeS004G005082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G005082E0AtanReduced = N3.frac (131295595090000000000) (478811294502237188209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (478811294502237188209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478811294502237188208 rfl
  have hInt12 : (1 : Int) * 478811294502237188209 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571553466217762811791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (478811294502237188209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478811294502237188208 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131295595090000000000 : Int) * 8 < (3 : Int) * 478811294502237188209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386069122786711564626 rfl
  have hBridge25 : q11EdgeS004G005082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082E0AtanIndex]
theorem q11EdgeS004G005082E0AtanRatio_exact : (q11EdgeS004G005082E0AtanReduced - (q11EdgeS004G005082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082E0AtanReduced * ((q11EdgeS004G005082E0AtanIndex : Rat) / 4)) = q11EdgeS004G005082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G005082E0AtanReduced = N3.frac (131295595090000000000) (478811294502237188209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915245178008948752836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (1 : Int) * 478811294502237188209) * (1915245178008948752836 : Int) = (46371085857762811791 : Int) * 478811294502237188209 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082E0AtanReduced - ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (46371085857762811791) (1915245178008948752836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (478811294502237188209 : Int) = (32823898772500000000 : Int) * 478811294502237188209 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082E0AtanReduced * ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (478811294502237188209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 478811294502237188209 + (32823898772500000000 : Int) * 1) * (478811294502237188209 : Int) = (511635193274737188209 : Int) * 1 * 478811294502237188209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082E0AtanReduced * ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (511635193274737188209) (478811294502237188209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915245178008948752836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (478811294502237188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2046540773098948752836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (511635193274737188209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46371085857762811791 : Int) * 478811294502237188209 * (2046540773098948752836 : Int) = (46371085857762811791 : Int) * 1915245178008948752836 * (511635193274737188209 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082E0AtanReduced - ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082E0AtanReduced * ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (46371085857762811791) (2046540773098948752836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082E0AtanRatio = N3.frac (46371085857762811791) (2046540773098948752836) := rfl
  have hInt35 : (2046540773098948752836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2046540773098948752836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (46371085857762811791 : Int) * 2046540773098948752836 = (46371085857762811791 : Int) * 2046540773098948752836 := rfl
  have hBridge38 : ((q11EdgeS004G005082E0AtanReduced - ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082E0AtanReduced * ((q11EdgeS004G005082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082E0AtanDown_exact : rdn q11EdgeS004G005082E0AtanRatio = q11EdgeS004G005082E0AtanDown := by
  have hBridge1 : q11EdgeS004G005082E0AtanRatio = N3.frac (46371085857762811791) (2046540773098948752836) := rfl
  have hInt2 : 0 < (2046540773098948752836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24913038021 : Int) * 2046540773098948752836 ≤ (46371085857762811791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1468598123507336329260 rfl
  have hInt4 : (46371085857762811791 : Int) * 1099511627776 < ((24913038021 : Int)+1) * 2046540773098948752836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577942649591612423575 rfl
  have hBridge5 : (rdn q11EdgeS004G005082E0AtanRatio) = N3.frac (24913038021) 1099511627776 := root129_rdn_cert (24913038021 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24913038021 : Int) * 1099511627776 = (24913038021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082E0AtanRatio) = q11EdgeS004G005082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082E0AtanUp_exact : rup q11EdgeS004G005082E0AtanRatio = q11EdgeS004G005082E0AtanUp := by
  have hBridge1 : q11EdgeS004G005082E0AtanRatio = N3.frac (46371085857762811791) (2046540773098948752836) := rfl
  have hInt2 : 0 < (2046540773098948752836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24913038022 : Int)-1) * 2046540773098948752836 < (46371085857762811791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468598123507336329259 rfl
  have hInt4 : (46371085857762811791 : Int) * 1099511627776 ≤ (24913038022 : Int) * 2046540773098948752836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577942649591612423576 rfl
  have hBridge5 : (rup q11EdgeS004G005082E0AtanRatio) = N3.frac (24913038022) 1099511627776 := root129_rup_cert (24913038022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082E0AtanUp = N3.frac (12456519011) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24913038022 : Int) * 549755813888 = (12456519011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082E0AtanRatio) = q11EdgeS004G005082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082E0AtanH0 : Rat := ((993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G005082E0AtanH1 : Rat := ((822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G005082E0AtanH2 : Rat := ((135997353685974766613958105664449366877866376301736602030140658710153361477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G005082E0AtanH3 : Rat := ((16070101206468091394306524650894808276307200748055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G005082E0AtanH4 : Rat := ((13292598080589998797399967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082E0AtanP1 : Rat := ((620659463435791596441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082E0AtanP2 : Rat := ((385218169552404725643881857894595403866481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082E0AtanP3 : Rat := ((239089302420113308464116316955201780462321051316457898998794121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082E0AtanP4 : Rat := ((148393038153305235224118011614640859646612615630628696656180469289466248524475323361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082E0AtanP5 : Rat := ((92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082E0AtanP6 : Rat := ((57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082E0AtanH6_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 6 0 = q11EdgeS004G005082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082E0AtanH5_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 5 1 = q11EdgeS004G005082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-620659463435791596441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH6)) = q11EdgeS004G005082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E0AtanDown ^ 2) 5 0 q11EdgeS004G005082E0AtanH6 q11EdgeS004G005082E0AtanH5 q11EdgeS004G005082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4823b1483d51bc59 : q11EdgeS004G005082E0AtanH4 = N3.frac (13292598080589998797399967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanH4_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 4 2 = q11EdgeS004G005082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH4 = N3.frac (13292598080589998797399967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4823b1483d51bc59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-620659463435791596441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-620659463435791596441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH5) = N3.frac (-620659463435791596441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-620659463435791596441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292598080589998797399967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH5)) = N3.frac (13292598080589998797399967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292598080589998797399967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292598080589998797399967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH5)) = q11EdgeS004G005082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E0AtanDown ^ 2) 4 1 q11EdgeS004G005082E0AtanH5 q11EdgeS004G005082E0AtanH4 q11EdgeS004G005082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d77d7a7130eeb85 : q11EdgeS004G005082E0AtanH3 = N3.frac (16070101206468091394306524650894808276307200748055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanH3_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 3 3 = q11EdgeS004G005082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH3 = N3.frac (16070101206468091394306524650894808276307200748055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d77d7a7130eeb85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E0AtanH4 = N3.frac (13292598080589998797399967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4823b1483d51bc59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-620659463435791596441 : Int) * (13292598080589998797399967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-916686310262957990572644140614991415436746383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH4) = N3.frac (-916686310262957990572644140614991415436746383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-916686310262957990572644140614991415436746383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070101206468091394306524650894808276307200748055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH4)) = N3.frac (16070101206468091394306524650894808276307200748055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070101206468091394306524650894808276307200748055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070101206468091394306524650894808276307200748055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH4)) = q11EdgeS004G005082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E0AtanDown ^ 2) 3 2 q11EdgeS004G005082E0AtanH4 q11EdgeS004G005082E0AtanH3 q11EdgeS004G005082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7ba93f101a00b0a : q11EdgeS004G005082E0AtanH2 = N3.frac (135997353685974766613958105664449366877866376301736602030140658710153361477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanH2_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 2 4 = q11EdgeS004G005082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH2 = N3.frac (135997353685974766613958105664449366877866376301736602030140658710153361477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7ba93f101a00b0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E0AtanH3 = N3.frac (16070101206468091394306524650894808276307200748055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d77d7a7130eeb85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-620659463435791596441 : Int) * (16070101206468091394306524650894808276307200748055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9974060392165352791160378551071768169976751537211549044603757875672255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH3) = N3.frac (-9974060392165352791160378551071768169976751537211549044603757875672255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9974060392165352791160378551071768169976751537211549044603757875672255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135997353685974766613958105664449366877866376301736602030140658710153361477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH3)) = N3.frac (135997353685974766613958105664449366877866376301736602030140658710153361477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135997353685974766613958105664449366877866376301736602030140658710153361477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135997353685974766613958105664449366877866376301736602030140658710153361477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH3)) = q11EdgeS004G005082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E0AtanDown ^ 2) 2 3 q11EdgeS004G005082E0AtanH3 q11EdgeS004G005082E0AtanH2 q11EdgeS004G005082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_daa65360a3f85e57 : q11EdgeS004G005082E0AtanH1 = N3.frac (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanH1_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 1 5 = q11EdgeS004G005082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH1 = N3.frac (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daa65360a3f85e57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E0AtanH2 = N3.frac (135997353685974766613958105664449366877866376301736602030140658710153361477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7ba93f101a00b0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-620659463435791596441 : Int) * (135997353685974766613958105664449366877866376301736602030140658710153361477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-84408044567424673152731825500133593058509086352108861379881254368907737241040772145004379703357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH2) = N3.frac (-84408044567424673152731825500133593058509086352108861379881254368907737241040772145004379703357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-84408044567424673152731825500133593058509086352108861379881254368907737241040772145004379703357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH2)) = N3.frac (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH2)) = q11EdgeS004G005082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E0AtanDown ^ 2) 1 4 q11EdgeS004G005082E0AtanH2 q11EdgeS004G005082E0AtanH1 q11EdgeS004G005082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8d40f3c679ac8ce7 : q11EdgeS004G005082E0AtanH0 = N3.frac (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanH0_exact : hsum (-q11EdgeS004G005082E0AtanDown ^ 2) 0 6 = q11EdgeS004G005082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge8 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (-620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E0AtanH0 = N3.frac (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d40f3c679ac8ce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E0AtanH1 = N3.frac (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daa65360a3f85e57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-620659463435791596441 : Int) * (822101784695848107702625161398777163342865713848254989845471375248447871213823489442405390331471689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-170081750859643918015292134948076430343211569158856826390124946796791787281584571979249868641042588156699600171434886283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH1) = N3.frac (-170081750859643918015292134948076430343211569158856826390124946796791787281584571979249868641042588156699600171434886283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-170081750859643918015292134948076430343211569158856826390124946796791787281584571979249868641042588156699600171434886283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH1)) = N3.frac (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082E0AtanDown ^ 2)) * q11EdgeS004G005082E0AtanH1)) = q11EdgeS004G005082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E0AtanDown ^ 2) 0 5 q11EdgeS004G005082E0AtanH1 q11EdgeS004G005082E0AtanH0 q11EdgeS004G005082E0AtanH1_exact hBridge33
theorem q11EdgeS004G005082E0AtanP0_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c68412289834875d : q11EdgeS004G005082E0AtanP1 = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanP1_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP1 = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c68412289834875d
  have hBridge2 : q11EdgeS004G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge10 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (620659463435791596441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0AtanP0 * (q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (620659463435791596441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (620659463435791596441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E0AtanP0 * (q11EdgeS004G005082E0AtanDown ^ 2)) = q11EdgeS004G005082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0AtanDown ^ 2) 0 q11EdgeS004G005082E0AtanP0 q11EdgeS004G005082E0AtanP1 q11EdgeS004G005082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b02df7cd996aa62 : q11EdgeS004G005082E0AtanP2 = N3.frac (385218169552404725643881857894595403866481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanP2_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP2 = N3.frac (385218169552404725643881857894595403866481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b02df7cd996aa62
  have hBridge2 : q11EdgeS004G005082E0AtanP1 = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c68412289834875d
  have hBridge3 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge10 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (620659463435791596441 : Int) * (620659463435791596441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (385218169552404725643881857894595403866481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0AtanP1 * (q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (385218169552404725643881857894595403866481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385218169552404725643881857894595403866481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (385218169552404725643881857894595403866481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E0AtanP1 * (q11EdgeS004G005082E0AtanDown ^ 2)) = q11EdgeS004G005082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0AtanDown ^ 2) 1 q11EdgeS004G005082E0AtanP1 q11EdgeS004G005082E0AtanP2 q11EdgeS004G005082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0979ee0297d4785b : q11EdgeS004G005082E0AtanP3 = N3.frac (239089302420113308464116316955201780462321051316457898998794121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanP3_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP3 = N3.frac (239089302420113308464116316955201780462321051316457898998794121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0979ee0297d4785b
  have hBridge2 : q11EdgeS004G005082E0AtanP2 = N3.frac (385218169552404725643881857894595403866481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b02df7cd996aa62
  have hBridge3 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge10 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385218169552404725643881857894595403866481 : Int) * (620659463435791596441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (239089302420113308464116316955201780462321051316457898998794121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0AtanP2 * (q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (239089302420113308464116316955201780462321051316457898998794121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239089302420113308464116316955201780462321051316457898998794121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (239089302420113308464116316955201780462321051316457898998794121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E0AtanP2 * (q11EdgeS004G005082E0AtanDown ^ 2)) = q11EdgeS004G005082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0AtanDown ^ 2) 2 q11EdgeS004G005082E0AtanP2 q11EdgeS004G005082E0AtanP3 q11EdgeS004G005082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5acda9c0340237ce : q11EdgeS004G005082E0AtanP4 = N3.frac (148393038153305235224118011614640859646612615630628696656180469289466248524475323361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanP4_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP4 = N3.frac (148393038153305235224118011614640859646612615630628696656180469289466248524475323361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5acda9c0340237ce
  have hBridge2 : q11EdgeS004G005082E0AtanP3 = N3.frac (239089302420113308464116316955201780462321051316457898998794121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0979ee0297d4785b
  have hBridge3 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge10 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239089302420113308464116316955201780462321051316457898998794121 : Int) * (620659463435791596441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (148393038153305235224118011614640859646612615630628696656180469289466248524475323361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0AtanP3 * (q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (148393038153305235224118011614640859646612615630628696656180469289466248524475323361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148393038153305235224118011614640859646612615630628696656180469289466248524475323361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (148393038153305235224118011614640859646612615630628696656180469289466248524475323361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E0AtanP3 * (q11EdgeS004G005082E0AtanDown ^ 2)) = q11EdgeS004G005082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0AtanDown ^ 2) 3 q11EdgeS004G005082E0AtanP3 q11EdgeS004G005082E0AtanP4 q11EdgeS004G005082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0bd12fe769f192bd : q11EdgeS004G005082E0AtanP5 = N3.frac (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanP5_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP5 = N3.frac (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bd12fe769f192bd
  have hBridge2 : q11EdgeS004G005082E0AtanP4 = N3.frac (148393038153305235224118011614640859646612615630628696656180469289466248524475323361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5acda9c0340237ce
  have hBridge3 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge10 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148393038153305235224118011614640859646612615630628696656180469289466248524475323361 : Int) * (620659463435791596441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0AtanP4 * (q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E0AtanP4 * (q11EdgeS004G005082E0AtanDown ^ 2)) = q11EdgeS004G005082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0AtanDown ^ 2) 4 q11EdgeS004G005082E0AtanP4 q11EdgeS004G005082E0AtanP5 q11EdgeS004G005082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3670e3cecb3d2e10 : q11EdgeS004G005082E0AtanP6 = N3.frac (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanP6_exact : (q11EdgeS004G005082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G005082E0AtanP6 = N3.frac (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3670e3cecb3d2e10
  have hBridge2 : q11EdgeS004G005082E0AtanP5 = N3.frac (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bd12fe769f192bd
  have hBridge3 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24913038021 : Int) * (24913038021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (620659463435791596441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E0AtanDown ^ 2) = (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanDown) := pow_two q11EdgeS004G005082E0AtanDown
  have hBridge10 : (q11EdgeS004G005082E0AtanDown ^ 2) = N3.frac (620659463435791596441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92101543437837377966848880696452173593851876100597340082577255392592118566886465943257976972399891758201 : Int) * (620659463435791596441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E0AtanP5 * (q11EdgeS004G005082E0AtanDown ^ 2)) = N3.frac (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E0AtanP5 * (q11EdgeS004G005082E0AtanDown ^ 2)) = q11EdgeS004G005082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E0AtanDown ^ 2) 5 q11EdgeS004G005082E0AtanP5 q11EdgeS004G005082E0AtanP6 q11EdgeS004G005082E0AtanP5_exact hBridge19
def q11EdgeS004G005082E0AtanSeries : QI := ⟨((389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411 : Rat) / (5005 * 2 ^ 520)), ((389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G005082E0AtanShifted : QI := ⟨((438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G005082E0AtanPositive : QI := ⟨((2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G005082E0AtanValue : QI := ⟨((1432843161609 : Rat) / 1099511627776), ((1432843161611 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cecd872cc3f69286 : q11EdgeS004G005082E0AtanSeries.lo = N3.frac (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44ec3ac5ec327a4a : q11EdgeS004G005082E0AtanSeries.hi = N3.frac (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanSeries_exact : atser q11EdgeS004G005082E0AtanRatio = q11EdgeS004G005082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082E0AtanRatio q11EdgeS004G005082E0AtanDown q11EdgeS004G005082E0AtanUp q11EdgeS004G005082E0AtanH0 q11EdgeS004G005082E0AtanP6 q11EdgeS004G005082E0AtanSeries
    q11EdgeS004G005082E0AtanDown_exact q11EdgeS004G005082E0AtanUp_exact q11EdgeS004G005082E0AtanH0_exact q11EdgeS004G005082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E0AtanDown = N3.frac (24913038021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082E0AtanUp = N3.frac (12456519011) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082E0AtanH0 = N3.frac (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d40f3c679ac8ce7
  have hBridge7 : q11EdgeS004G005082E0AtanP6 = N3.frac (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3670e3cecb3d2e10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24913038021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24913038021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24913038021 : Int) * (993996121312600163099513589086211495186593518670092195613413727321352542689202275360434211144212022514666021609336350063477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (24763463162987336289668983251510957626430862820100180224892345606360182381161121872214208981304896030993182626470204097708768264459017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanH0) = N3.frac (24763463162987336289668983251510957626430862820100180224892345606360182381161121872214208981304896030993182626470204097708768264459017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24913038021 : Int) * (57163694531736399539687716483925664560843726177408452503243023736284619385009979089728094490365053345413323130425012144162641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) = N3.frac (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) / (13 : Rat)) = N3.frac (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((24763463162987336289668983251510957626430862820100180224892345606360182381161121872214208981304896030993182626470204097708768264459017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanH0) - ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) / (13 : Rat))) = N3.frac (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((24763463162987336289668983251510957626430862820100180224892345606360182381161121872214208981304896030993182626470204097708768264459017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1424121295289978712881886979230708516541992018097089768460066076145064200016267246526810988590345192163975365108237069436910608440773461 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (389183470010544858186100809413626640785414350657180852652764276786376995147499104259958218342707025302812659308667494741914863174279824552303011659549092039381 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanH0) + ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) / (13 : Rat))) = N3.frac (389183470010544858186100809413626640785414350657180852652764276786376995147499104259958218342707025302812659308667494741914863174279824552303011659549092039381) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12456519011 : Int) * 1099511627776 - (24913038021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G005082E0AtanUp - q11EdgeS004G005082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((389183470010544858186100809413626640785414350657180852652764276786376995147499104259958218342707025302812659308667494741914863174279824552303011659549092039381 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanH0) + ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G005082E0AtanUp - q11EdgeS004G005082E0AtanDown)) = N3.frac (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082E0AtanSeries.lo = N3.frac (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cecd872cc3f69286
  have hBridge52 : q11EdgeS004G005082E0AtanSeries.hi = N3.frac (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44ec3ac5ec327a4a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanH0) - ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) / (13 : Rat))) = q11EdgeS004G005082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanH0) + ((q11EdgeS004G005082E0AtanDown * q11EdgeS004G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G005082E0AtanUp - q11EdgeS004G005082E0AtanDown)) = q11EdgeS004G005082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_94ad449204363c84 : q11EdgeS004G005082E0AtanShifted.lo = N3.frac (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f62c073778b01cb9 : q11EdgeS004G005082E0AtanShifted.hi = N3.frac (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanShifted_exact : atanS q11EdgeS004G005082E0AtanReduced = q11EdgeS004G005082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082E0AtanReduced q11EdgeS004G005082E0AtanRatio q11EdgeS004G005082E0AtanIndex q11EdgeS004G005082E0AtanSeries q11EdgeS004G005082E0AtanShifted
    q11EdgeS004G005082E0AtanIndex_exact q11EdgeS004G005082E0AtanRatio_exact q11EdgeS004G005082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082E0AtanSeries.lo = N3.frac (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cecd872cc3f69286
  have hBridge9 : q11EdgeS004G005082E0AtanSeries.hi = N3.frac (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44ec3ac5ec327a4a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (389183470010544858185004236016253357176495297683173207095026942932442236025784853381326518908694499522987014847452928943948602143146482008836590491049696474411 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082E0AtanSeries.lo) = N3.frac (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (389183470026169209680432350531691534920529148017452586356802457396427075730424089812751145271409157348645436624322428532177503321871541670577849527507074370261 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082E0AtanSeries.hi) = N3.frac (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082E0AtanShifted.lo = N3.frac (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ad449204363c84
  have hBridge21 : q11EdgeS004G005082E0AtanShifted.hi = N3.frac (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f62c073778b01cb9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082E0AtanSeries.lo) = q11EdgeS004G005082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082E0AtanSeries.hi) = q11EdgeS004G005082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9045d83b6c532a42 : q11EdgeS004G005082E0AtanPositive.lo = N3.frac (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65deb18fad4fb315 : q11EdgeS004G005082E0AtanPositive.hi = N3.frac (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E0AtanPositive_exact : atanP q11EdgeS004G005082E0AtanMagnitude = q11EdgeS004G005082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082E0AtanMagnitude q11EdgeS004G005082E0AtanReduced q11EdgeS004G005082E0AtanShifted q11EdgeS004G005082E0AtanPositive
    q11EdgeS004G005082E0AtanReduced_exact q11EdgeS004G005082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E0AtanMagnitude = N3.frac (478811294502237188209) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (478811294502237188209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347515699412237188208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082E0AtanShifted.lo = N3.frac (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ad449204363c84
  have hBridge24 : q11EdgeS004G005082E0AtanShifted.hi = N3.frac (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f62c073778b01cb9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (438471810908104140251506183690826819063549105388823442349184027696412249897976151819780293352537518932378533655810630524506179726134481245948093189583978578912588106881392837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082E0AtanShifted.hi) = N3.frac (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (438471810906614085975060181989052996339443436001608614590947234355614626904634846464264978297108067336449213055455474614406170836245773001985132508966077759312298474885521211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082E0AtanShifted.lo) = N3.frac (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082E0AtanPositive.lo = N3.frac (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9045d83b6c532a42
  have hBridge46 : q11EdgeS004G005082E0AtanPositive.hi = N3.frac (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65deb18fad4fb315
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082E0AtanShifted.hi) = q11EdgeS004G005082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082E0AtanShifted.lo) = q11EdgeS004G005082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082E0AtanValue_exact : atanI q11EdgeS004G005082E0AtanArgument = q11EdgeS004G005082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082E0AtanArgument q11EdgeS004G005082E0AtanMagnitude q11EdgeS004G005082E0AtanPositive q11EdgeS004G005082E0AtanValue
    q11EdgeS004G005082E0AtanMagnitude_exact q11EdgeS004G005082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E0AtanArgument = N3.frac (478811294502237188209) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (478811294502237188209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478811294502237188209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082E0AtanPositive.lo = N3.frac (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9045d83b6c532a42
  have hBridge10 : q11EdgeS004G005082E0AtanPositive.hi = N3.frac (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65deb18fad4fb315
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1432843161609 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 434582350734245916971591033865702886978041468858317080428889169685660413750681034695772832275221122751911703385167057938206383835247269060249829928160235030328577462766665728 rfl
  have hInt13 : (2135014075587506629745490330516439676150832318381390619638347341933878545011435142914509256391894409010585558121728602187741510880502418243730103696928792992585736307801497403 : Int) * 1099511627776 < ((1432843161609 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1203749648517773088970010409396510488706387875186236846707498160046454551349858580023303848933893907902107082020676757601906853065968370162941098130322452969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G005082E0AtanPositive.lo) = N3.frac (1432843161609) 1099511627776 := root129_rdn_cert (1432843161609 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1432843161611 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 434582363458785554989670678957670705447615517733302421927850507021522365598350692373730858416073854420149452421792398960006327772360001478631473489911573379257458715938258943 rfl
  have hInt17 : (2135014075588996684030127992214473593904645994984916514275006281994898937640458384918685146272826558680110262128129333251111613697420345565393630562052772008301980580089782469 : Int) * 1099511627776 ≤ (1432843161611 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1203749635793233450951930764304542670236813826311251505208536822710592599502188922345345822793041176233869332984051416580106909128855637744559454568571114620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G005082E0AtanPositive.hi) = N3.frac (1432843161611) 1099511627776 := root129_rup_cert (1432843161611 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082E0AtanValue.lo = N3.frac (1432843161609) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082E0AtanValue.hi = N3.frac (1432843161611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1432843161609 : Int) * 1099511627776 = (1432843161609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082E0AtanPositive.lo) = q11EdgeS004G005082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1432843161611 : Int) * 1099511627776 = (1432843161611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082E0AtanPositive.hi) = q11EdgeS004G005082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082E0 : EV := ⟨⟨((456325387051 : Rat) / 1099511627776), ((456325387083 : Rat) / 1099511627776)⟩, ⟨((1825762643125 : Rat) / 2199023255552), ((114110165197 : Rat) / 137438953472)⟩, ⟨((1432843161609 : Rat) / 1099511627776), ((1432843161611 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082E0AtU_exact : edge q11EdgeS004G005082E0U q11EdgeS004G005082Y = q11EdgeS004G005082E0 := by
  refine q11Edge082_exact q11EdgeS004G005082E0U q11EdgeS004G005082Y q11EdgeS004G005082E0LogArgument q11EdgeS004G005082E0AtanArgument q11EdgeS004G005082E0LogValue q11EdgeS004G005082E0AtanValue q11EdgeS004G005082E0
    q11EdgeS004G005082E0LogArgument_exact q11EdgeS004G005082E0AtanArgument_exact q11EdgeS004G005082E0LogValue_exact q11EdgeS004G005082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E0U = N3.frac (478811294502237188209) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (478811294502237188209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478811294502237188209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082E0LogValue.lo = N3.frac (1825762643125) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082E0LogValue.hi = N3.frac (114110165197) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1825762643125 : Int) * (2199023255552 : Int) = (1825762643125 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) = N3.frac (1825762643125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (114110165197 : Int) * (137438953472 : Int) = (114110165197 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) = N3.frac (114110165197) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082E0AtanValue.lo = N3.frac (1432843161609) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082E0AtanValue.hi = N3.frac (1432843161611) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1825762643125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-373260612427 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) - (1 : Rat)) = N3.frac (-373260612427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (478811294502237188209 : Int) * (-373260612427 : Int) * (475948065229504520887897948160000 : Int) = (-178721397022869710992505803273243 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) - (1 : Rat))) = N3.frac (-178721397022869710992505803273243) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1432843161609 : Int) * (371834425960550406943670272 : Int) = (293946868084516713905953125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.lo) = N3.frac (293946868084516713905953125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-178721397022869710992505803273243 : Int) * 371834425960550406943670272 + (293946868084516713905953125 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (197530594125311682807114196726757 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.lo)) = N3.frac (197530594125311682807114196726757) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((114110165197 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-23328788275 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) - (1 : Rat)) = N3.frac (-23328788275) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1189870163073761302219744870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (478811294502237188209 : Int) * (-23328788275 : Int) * (1189870163073761302219744870400 : Int) = (-446803492524854515102363497979 : Int) * 216436121822655205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) - (1 : Rat))) = N3.frac (-446803492524854515102363497979) (1189870163073761302219744870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1432843161611 : Int) * (371834425960550406943670272 : Int) = (293946868084927012640609375 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.hi) = N3.frac (293946868084927012640609375) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1189870163073761302219744870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1189870163073761302219744870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-446803492524854515102363497979 : Int) * 371834425960550406943670272 + (293946868084927012640609375 : Int) * 1189870163073761302219744870400) * (1189870163073761302219744870400 : Int) = (493826485346911925347586502021 : Int) * 1189870163073761302219744870400 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.hi)) = N3.frac (493826485346911925347586502021) (1189870163073761302219744870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (456325387051 : Int) * 475948065229504520887897948160000 ≤ (197530594125311682807114196726757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253585647475578100254546887442432 rfl
  have hInt80 : (197530594125311682807114196726757 : Int) * 1099511627776 < ((456325387051 : Int)+1) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222362417753926420633351060717567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.lo))) = N3.frac (456325387051) 1099511627776 := root129_rdn_cert (456325387051 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1189870163073761302219744870400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((456325387083 : Int)-1) * 1189870163073761302219744870400 < (493826485346911925347586502021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727553940733565621511699562495 rfl
  have hInt84 : (493826485346911925347586502021 : Int) * 1099511627776 ≤ (456325387083 : Int) * 1189870163073761302219744870400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462316222340195680708045307904 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.hi))) = N3.frac (456325387083) 1099511627776 := root129_rup_cert (456325387083 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082E0.g.lo = N3.frac (456325387051) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (456325387051 : Int) * 1099511627776 = (456325387051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.lo))) = q11EdgeS004G005082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082E0.g.hi = N3.frac (456325387083) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (456325387083 : Int) * 1099511627776 = (456325387083 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E0AtanValue.hi))) = q11EdgeS004G005082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082E0.l.lo = N3.frac (1825762643125) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1825762643125 : Int) * 2199023255552 = (1825762643125 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.lo) = q11EdgeS004G005082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082E0.l.hi = N3.frac (114110165197) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (114110165197 : Int) * 137438953472 = (114110165197 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E0LogValue.hi) = q11EdgeS004G005082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082E0.a.lo = N3.frac (1432843161609) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1432843161609 : Int) * 1099511627776 = (1432843161609 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082E0AtanValue.lo = q11EdgeS004G005082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082E0.a.hi = N3.frac (1432843161611) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1432843161611 : Int) * 1099511627776 = (1432843161611 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082E0AtanValue.hi = q11EdgeS004G005082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082E0_exact : edge (q11EdgeS004G005082X) q11EdgeS004G005082Y = q11EdgeS004G005082E0 := by
  rw [q11EdgeS004G005082E0U_exact]
  exact q11EdgeS004G005082E0AtU_exact

end Li2Lean.P0.Q11Data
end
