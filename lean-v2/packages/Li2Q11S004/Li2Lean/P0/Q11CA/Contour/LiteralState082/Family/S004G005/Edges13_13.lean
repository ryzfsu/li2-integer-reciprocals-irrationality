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
def q11EdgeS004G005082F04U : Rat := ((1452773842704185610709 : Rat) / 216436121822655205000)
def q11EdgeS004G005082F04LogArgument : Rat := ((2127790371335523066905637922285607295482681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082F04AtanArgument : Rat := ((1452773842704185610709 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082F04U_exact : q11EdgeS004G005082X + frequencyEdge 4 = q11EdgeS004G005082F04U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 2 + (9 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (1452773842704185610709 : Int) * 216436121822655205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G005082X + frequencyEdge 4) = N3.frac (1452773842704185610709) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082F04U = N3.frac (1452773842704185610709) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1452773842704185610709 : Int) * 216436121822655205000 = (1452773842704185610709 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X + frequencyEdge 4) = q11EdgeS004G005082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082F04LogArgument_exact : q11EdgeS004G005082F04U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082F04LogArgument := by
  have hBridge1 : q11EdgeS004G005082F04U = N3.frac (1452773842704185610709) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1452773842704185610709 : Int) * (1452773842704185610709 : Int) * (46844594829631244658081196313592025000000 : Int) = (2110551838045485834797537922285607295482681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082F04U * q11EdgeS004G005082F04U) = N3.frac (2110551838045485834797537922285607295482681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04U ^ 2) = (q11EdgeS004G005082F04U * q11EdgeS004G005082F04U) := pow_two q11EdgeS004G005082F04U
  have hBridge8 : (q11EdgeS004G005082F04U ^ 2) = N3.frac (2110551838045485834797537922285607295482681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2110551838045485834797537922285607295482681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (2127790371335523066905637922285607295482681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082F04U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (2127790371335523066905637922285607295482681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082F04LogArgument = N3.frac (2127790371335523066905637922285607295482681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2127790371335523066905637922285607295482681 : Int) * 46844594829631244658081196313592025000000 = (2127790371335523066905637922285607295482681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082F04U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082F04AtanArgument_exact : q11EdgeS004G005082F04U / q11EdgeS004G005082Y = q11EdgeS004G005082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G005082F04U = N3.frac (1452773842704185610709) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1452773842704185610709 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (1452773842704185610709 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082F04U / q11EdgeS004G005082Y) = N3.frac (1452773842704185610709) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082F04AtanArgument = N3.frac (1452773842704185610709) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1452773842704185610709 : Int) * 131295595090000000000 = (1452773842704185610709 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082F04U / q11EdgeS004G005082Y) = q11EdgeS004G005082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082F04LogK : Int := 6
def q11EdgeS004G005082F04LogDown : Rat := ((780349587043 : Rat) / 1099511627776)
def q11EdgeS004G005082F04LogUp : Rat := ((195087396761 : Rat) / 274877906944)
def q11EdgeS004G005082F04LogY : Rat := ((-319162040733 : Rat) / 1879861214819)
theorem q11EdgeS004G005082F04LogK_exact : logRed q11EdgeS004G005082F04LogArgument = q11EdgeS004G005082F04LogK := by
  have hBridge1 : q11EdgeS004G005082F04LogArgument = N3.frac (2127790371335523066905637922285607295482681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20914357879741130032650564739943286627721 : Int) * 2127790371335523066905637922285607295482681 + (-949978743140486069405245647526617586336858 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082F04LogArgument.num = (2127790371335523066905637922285607295482681 : Int) ∧ q11EdgeS004G005082F04LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (20914357879741130032650564739943286627721) (-949978743140486069405245647526617586336858) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2127790371335523066905637922285607295482681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2127790371335523066905637922285607295482681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2127790371335523066905637922285607295482681 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1499027034548199829058598282034944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2127790371335523066905637922285607295482681 : Int) * 1 * (1499027034548199829058598282034944800000000 : Int) = (2127790371335523066905637922285607295482681 : Int) * 46844594829631244658081196313592025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082F04LogArgument / pow2z (5 : Int)) = N3.frac (2127790371335523066905637922285607295482681) (1499027034548199829058598282034944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1499027034548199829058598282034944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1499027034548199829058598282034944799999999 rfl
  have hInt41 : (4 : Int) * 1499027034548199829058598282034944800000000 < (2127790371335523066905637922285607295482681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387262975813769884482520638717042686448042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G005082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2127790371335523066905637922285607295482681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G005082F04LogDown_exact : rdn (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK) = q11EdgeS004G005082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogArgument = N3.frac (2127790371335523066905637922285607295482681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2998054069096399658117196564069889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2127790371335523066905637922285607295482681 : Int) * 1 * (2998054069096399658117196564069889600000000 : Int) = (2127790371335523066905637922285607295482681 : Int) * 46844594829631244658081196313592025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK) = N3.frac (2127790371335523066905637922285607295482681) (2998054069096399658117196564069889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2998054069096399658117196564069889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (780349587043 : Int) * 2998054069096399658117196564069889600000000 ≤ (2127790371335523066905637922285607295482681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259196975972985655125823082263145126547456 rfl
  have hInt18 : (2127790371335523066905637922285607295482681 : Int) * 1099511627776 < ((780349587043 : Int)+1) * 2998054069096399658117196564069889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738857093123414002991373481806744473452543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK)) = N3.frac (780349587043) 1099511627776 := root129_rdn_cert (780349587043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F04LogDown = N3.frac (780349587043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780349587043 : Int) * 1099511627776 = (780349587043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK)) = q11EdgeS004G005082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F04LogUp_exact : rup (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK) = q11EdgeS004G005082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogArgument = N3.frac (2127790371335523066905637922285607295482681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2998054069096399658117196564069889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2127790371335523066905637922285607295482681 : Int) * 1 * (2998054069096399658117196564069889600000000 : Int) = (2127790371335523066905637922285607295482681 : Int) * 46844594829631244658081196313592025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK) = N3.frac (2127790371335523066905637922285607295482681) (2998054069096399658117196564069889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2998054069096399658117196564069889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((780349587044 : Int)-1) * 2998054069096399658117196564069889600000000 < (2127790371335523066905637922285607295482681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259196975972985655125823082263145126547455 rfl
  have hInt18 : (2127790371335523066905637922285607295482681 : Int) * 1099511627776 ≤ (780349587044 : Int) * 2998054069096399658117196564069889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1738857093123414002991373481806744473452544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK)) = N3.frac (780349587044) 1099511627776 := root129_rup_cert (780349587044 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F04LogUp = N3.frac (195087396761) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780349587044 : Int) * 274877906944 = (195087396761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082F04LogArgument / pow2z q11EdgeS004G005082F04LogK)) = q11EdgeS004G005082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F04LogY_exact : logCoordinate q11EdgeS004G005082F04LogDown = q11EdgeS004G005082F04LogY := by
  have hBridge1 : q11EdgeS004G005082F04LogDown = N3.frac (780349587043) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((780349587043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-319162040733 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082F04LogDown - (1 : Rat)) = N3.frac (-319162040733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((780349587043 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1879861214819 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082F04LogDown + (1 : Rat)) = N3.frac (1879861214819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-319162040733 : Int) * 1099511627776 * (1879861214819 : Int) = (-319162040733 : Int) * 1099511627776 * (1879861214819 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082F04LogDown - (1 : Rat)) / (q11EdgeS004G005082F04LogDown + (1 : Rat))) = N3.frac (-319162040733) (1879861214819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082F04LogDown = ((q11EdgeS004G005082F04LogDown - (1 : Rat)) / (q11EdgeS004G005082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082F04LogDown = N3.frac (-319162040733) (1879861214819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt23 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-319162040733 : Int) * 1879861214819 = (-319162040733 : Int) * 1879861214819 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082F04LogDown = q11EdgeS004G005082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082F04LogH0 : Rat := ((30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356 : Rat) / 30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055)
def q11EdgeS004G005082F04LogH1 : Rat := ((8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927 : Rat) / 25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765)
def q11EdgeS004G005082F04LogH2 : Rat := ((495677791592667710913875111820787418026447495319015946163750822617190080416 : Rat) / 2427266238975320435154645469452197108193956695241427439134778537469327039455)
def q11EdgeS004G005082F04LogH3 : Rat := ((20074811160786837386631998261290750468888695008545 : Rat) / 137371245444603159339268965079103516638069262254331)
def q11EdgeS004G005082F04LogH4 : Rat := ((39789439730992109477825972 : Rat) / 349853940511095880055073339)
def q11EdgeS004G005082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F04LogP1 : Rat := ((101864408244853151177289 : Rat) / 3533878186980766465202761)
def q11EdgeS004G005082F04LogP2 : Rat := ((10376357667074106643171159701272341606709389521 : Rat) / 12488295040418469030842633189009410603460842023121)
def q11EdgeS004G005082F04LogP3 : Rat := ((1056981533493448837861215462171956302383144075428137504615131629788569 : Rat) / 44132113435914917002811735808221765603526485368025953438814155226715037081)
def q11EdgeS004G005082F04LogP4 : Rat := ((107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441 : Rat) / 155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641)
def q11EdgeS004G005082F04LogP5 : Rat := ((10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449 : Rat) / 551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801)
def q11EdgeS004G005082F04LogP6 : Rat := ((1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761 : Rat) / 1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561)
theorem q11EdgeS004G005082F04LogH6_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 6 0 = q11EdgeS004G005082F04LogH6 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082F04LogH5_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 5 1 = q11EdgeS004G005082F04LogH5 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101864408244853151177289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3533878186980766465202761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH6)) = q11EdgeS004G005082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 5 0 q11EdgeS004G005082F04LogH6 q11EdgeS004G005082F04LogH5 q11EdgeS004G005082F04LogH6_exact hBridge32
theorem q11EdgeS004G005082F04LogH4_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 4 2 = q11EdgeS004G005082F04LogH4 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH4 = N3.frac (39789439730992109477825972) (349853940511095880055073339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38872660056788431117230371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101864408244853151177289 : Int) * (1 : Int) * (38872660056788431117230371 : Int) = (101864408244853151177289 : Int) * 3533878186980766465202761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH5) = N3.frac (101864408244853151177289) (38872660056788431117230371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38872660056788431117230371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349853940511095880055073339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38872660056788431117230371 + (101864408244853151177289 : Int) * 9) * (349853940511095880055073339 : Int) = (39789439730992109477825972 : Int) * 9 * 38872660056788431117230371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH5)) = N3.frac (39789439730992109477825972) (349853940511095880055073339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349853940511095880055073339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349853940511095880055073339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39789439730992109477825972 : Int) * 349853940511095880055073339 = (39789439730992109477825972 : Int) * 349853940511095880055073339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH5)) = q11EdgeS004G005082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 4 1 q11EdgeS004G005082F04LogH5 q11EdgeS004G005082F04LogH4 q11EdgeS004G005082F04LogH5_exact hBridge32
theorem q11EdgeS004G005082F04LogH3_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 3 3 = q11EdgeS004G005082F04LogH3 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH3 = N3.frac (20074811160786837386631998261290750468888695008545) (137371245444603159339268965079103516638069262254331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F04LogH4 = N3.frac (39789439730992109477825972) (349853940511095880055073339) := rfl
  have hInt19 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349853940511095880055073339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137371245444603159339268965079103516638069262254331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101864408244853151177289 : Int) * (39789439730992109477825972 : Int) * (137371245444603159339268965079103516638069262254331 : Int) = (450347525843528909593574678561676663450228972212 : Int) * 3533878186980766465202761 * 349853940511095880055073339 := rfl
  have hBridge23 : ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH4) = N3.frac (450347525843528909593574678561676663450228972212) (137371245444603159339268965079103516638069262254331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137371245444603159339268965079103516638069262254331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137371245444603159339268965079103516638069262254331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137371245444603159339268965079103516638069262254331 + (450347525843528909593574678561676663450228972212 : Int) * 7) * (137371245444603159339268965079103516638069262254331 : Int) = (20074811160786837386631998261290750468888695008545 : Int) * 7 * 137371245444603159339268965079103516638069262254331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH4)) = N3.frac (20074811160786837386631998261290750468888695008545) (137371245444603159339268965079103516638069262254331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137371245444603159339268965079103516638069262254331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137371245444603159339268965079103516638069262254331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20074811160786837386631998261290750468888695008545 : Int) * 137371245444603159339268965079103516638069262254331 = (20074811160786837386631998261290750468888695008545 : Int) * 137371245444603159339268965079103516638069262254331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH4)) = q11EdgeS004G005082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 3 2 q11EdgeS004G005082F04LogH4 q11EdgeS004G005082F04LogH3 q11EdgeS004G005082F04LogH4_exact hBridge32
theorem q11EdgeS004G005082F04LogH2_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 2 4 = q11EdgeS004G005082F04LogH2 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH2 = N3.frac (495677791592667710913875111820787418026447495319015946163750822617190080416) (2427266238975320435154645469452197108193956695241427439134778537469327039455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F04LogH3 = N3.frac (20074811160786837386631998261290750468888695008545) (137371245444603159339268965079103516638069262254331) := rfl
  have hInt19 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137371245444603159339268965079103516638069262254331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (485453247795064087030929093890439421638791339048285487826955707493865407891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101864408244853151177289 : Int) * (20074811160786837386631998261290750468888695008545 : Int) * (485453247795064087030929093890439421638791339048285487826955707493865407891 : Int) = (2044908759520724776589203586069599277531231254146091667359023024664934505 : Int) * 3533878186980766465202761 * 137371245444603159339268965079103516638069262254331 := rfl
  have hBridge23 : ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH3) = N3.frac (2044908759520724776589203586069599277531231254146091667359023024664934505) (485453247795064087030929093890439421638791339048285487826955707493865407891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485453247795064087030929093890439421638791339048285487826955707493865407891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2427266238975320435154645469452197108193956695241427439134778537469327039455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 485453247795064087030929093890439421638791339048285487826955707493865407891 + (2044908759520724776589203586069599277531231254146091667359023024664934505 : Int) * 5) * (2427266238975320435154645469452197108193956695241427439134778537469327039455 : Int) = (495677791592667710913875111820787418026447495319015946163750822617190080416 : Int) * 5 * 485453247795064087030929093890439421638791339048285487826955707493865407891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH3)) = N3.frac (495677791592667710913875111820787418026447495319015946163750822617190080416) (2427266238975320435154645469452197108193956695241427439134778537469327039455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2427266238975320435154645469452197108193956695241427439134778537469327039455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2427266238975320435154645469452197108193956695241427439134778537469327039455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495677791592667710913875111820787418026447495319015946163750822617190080416 : Int) * 2427266238975320435154645469452197108193956695241427439134778537469327039455 = (495677791592667710913875111820787418026447495319015946163750822617190080416 : Int) * 2427266238975320435154645469452197108193956695241427439134778537469327039455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH3)) = q11EdgeS004G005082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 2 3 q11EdgeS004G005082F04LogH3 q11EdgeS004G005082F04LogH2 q11EdgeS004G005082F04LogH3_exact hBridge32
theorem q11EdgeS004G005082F04LogH1_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 1 5 = q11EdgeS004G005082F04LogH1 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH1 = N3.frac (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927) (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F04LogH2 = N3.frac (495677791592667710913875111820787418026447495319015946163750822617190080416) (2427266238975320435154645469452197108193956695241427439134778537469327039455) := rfl
  have hInt19 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2427266238975320435154645469452197108193956695241427439134778537469327039455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8577663215909729207458854336370607042574193336660536810869768552021904942568054586081014096421935255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101864408244853151177289 : Int) * (495677791592667710913875111820787418026447495319015946163750822617190080416 : Int) * (8577663215909729207458854336370607042574193336660536810869768552021904942568054586081014096421935255 : Int) = (50491924920702742753021244758450188981119753758279781617940003240466847141134511274780002982872224 : Int) * 3533878186980766465202761 * 2427266238975320435154645469452197108193956695241427439134778537469327039455 := rfl
  have hBridge23 : ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH2) = N3.frac (50491924920702742753021244758450188981119753758279781617940003240466847141134511274780002982872224) (8577663215909729207458854336370607042574193336660536810869768552021904942568054586081014096421935255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8577663215909729207458854336370607042574193336660536810869768552021904942568054586081014096421935255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8577663215909729207458854336370607042574193336660536810869768552021904942568054586081014096421935255 + (50491924920702742753021244758450188981119753758279781617940003240466847141134511274780002982872224 : Int) * 3) * (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 : Int) = (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927 : Int) * 3 * 8577663215909729207458854336370607042574193336660536810869768552021904942568054586081014096421935255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH2)) = N3.frac (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927) (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927 : Int) * 25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 = (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927 : Int) * 25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH2)) = q11EdgeS004G005082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 1 4 q11EdgeS004G005082F04LogH2 q11EdgeS004G005082F04LogH1 q11EdgeS004G005082F04LogH2_exact hBridge32
theorem q11EdgeS004G005082F04LogH0_exact : hsum (q11EdgeS004G005082F04LogY ^ 2) 0 6 = q11EdgeS004G005082F04LogH0 := by
  have hBridge1 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt2 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge6 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge8 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F04LogH0 = N3.frac (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356) (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F04LogH1 = N3.frac (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927) (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765) := rfl
  have hInt19 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101864408244853151177289 : Int) * (8729138990671837435717918070645957609517552597935376155723588561743305483991458119905354105370551927 : Int) * (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) = (296396192590620477197394368290454741128365987975700212135523163037368502910809683958249791889554761922593400640703919195301 : Int) * 3533878186980766465202761 * 25732989647729187622376563009111821127722580009981610432609305656065714827704163758243042289265805765 := rfl
  have hBridge23 : ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH1) = N3.frac (296396192590620477197394368290454741128365987975700212135523163037368502910809683958249791889554761922593400640703919195301) (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 + (296396192590620477197394368290454741128365987975700212135523163037368502910809683958249791889554761922593400640703919195301 : Int) * 1) * (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) = (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356 : Int) * 1 * 30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH1)) = N3.frac (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356) (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356 : Int) * 30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 = (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356 : Int) * 30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F04LogY ^ 2) * q11EdgeS004G005082F04LogH1)) = q11EdgeS004G005082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 0 5 q11EdgeS004G005082F04LogH1 q11EdgeS004G005082F04LogH0 q11EdgeS004G005082F04LogH1_exact hBridge32
theorem q11EdgeS004G005082F04LogP0_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F04LogP0 := by
  have hBridge1 : q11EdgeS004G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082F04LogP1_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F04LogP1 := by
  have hBridge1 : q11EdgeS004G005082F04LogP1 = N3.frac (101864408244853151177289) (3533878186980766465202761) := rfl
  have hBridge2 : q11EdgeS004G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt4 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge8 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge10 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (101864408244853151177289 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1 * 3533878186980766465202761 := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogP0 * (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101864408244853151177289 : Int) * 3533878186980766465202761 = (101864408244853151177289 : Int) * 3533878186980766465202761 := rfl
  have hBridge19 : (q11EdgeS004G005082F04LogP0 * (q11EdgeS004G005082F04LogY ^ 2)) = q11EdgeS004G005082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 0 q11EdgeS004G005082F04LogP0 q11EdgeS004G005082F04LogP1 q11EdgeS004G005082F04LogP0_exact hBridge19
theorem q11EdgeS004G005082F04LogP2_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F04LogP2 := by
  have hBridge1 : q11EdgeS004G005082F04LogP2 = N3.frac (10376357667074106643171159701272341606709389521) (12488295040418469030842633189009410603460842023121) := rfl
  have hBridge2 : q11EdgeS004G005082F04LogP1 = N3.frac (101864408244853151177289) (3533878186980766465202761) := rfl
  have hBridge3 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt4 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge8 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge10 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge9.trans hBridge8
  have hInt11 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12488295040418469030842633189009410603460842023121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101864408244853151177289 : Int) * (101864408244853151177289 : Int) * (12488295040418469030842633189009410603460842023121 : Int) = (10376357667074106643171159701272341606709389521 : Int) * 3533878186980766465202761 * 3533878186980766465202761 := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogP1 * (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (10376357667074106643171159701272341606709389521) (12488295040418469030842633189009410603460842023121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12488295040418469030842633189009410603460842023121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12488295040418469030842633189009410603460842023121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10376357667074106643171159701272341606709389521 : Int) * 12488295040418469030842633189009410603460842023121 = (10376357667074106643171159701272341606709389521 : Int) * 12488295040418469030842633189009410603460842023121 := rfl
  have hBridge19 : (q11EdgeS004G005082F04LogP1 * (q11EdgeS004G005082F04LogY ^ 2)) = q11EdgeS004G005082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 1 q11EdgeS004G005082F04LogP1 q11EdgeS004G005082F04LogP2 q11EdgeS004G005082F04LogP1_exact hBridge19
theorem q11EdgeS004G005082F04LogP3_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F04LogP3 := by
  have hBridge1 : q11EdgeS004G005082F04LogP3 = N3.frac (1056981533493448837861215462171956302383144075428137504615131629788569) (44132113435914917002811735808221765603526485368025953438814155226715037081) := rfl
  have hBridge2 : q11EdgeS004G005082F04LogP2 = N3.frac (10376357667074106643171159701272341606709389521) (12488295040418469030842633189009410603460842023121) := rfl
  have hBridge3 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt4 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge8 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge10 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge9.trans hBridge8
  have hInt11 : (12488295040418469030842633189009410603460842023121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44132113435914917002811735808221765603526485368025953438814155226715037081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10376357667074106643171159701272341606709389521 : Int) * (101864408244853151177289 : Int) * (44132113435914917002811735808221765603526485368025953438814155226715037081 : Int) = (1056981533493448837861215462171956302383144075428137504615131629788569 : Int) * 12488295040418469030842633189009410603460842023121 * 3533878186980766465202761 := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogP2 * (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (1056981533493448837861215462171956302383144075428137504615131629788569) (44132113435914917002811735808221765603526485368025953438814155226715037081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44132113435914917002811735808221765603526485368025953438814155226715037081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44132113435914917002811735808221765603526485368025953438814155226715037081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1056981533493448837861215462171956302383144075428137504615131629788569 : Int) * 44132113435914917002811735808221765603526485368025953438814155226715037081 = (1056981533493448837861215462171956302383144075428137504615131629788569 : Int) * 44132113435914917002811735808221765603526485368025953438814155226715037081 := rfl
  have hBridge19 : (q11EdgeS004G005082F04LogP2 * (q11EdgeS004G005082F04LogY ^ 2)) = q11EdgeS004G005082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 2 q11EdgeS004G005082F04LogP2 q11EdgeS004G005082F04LogP3 q11EdgeS004G005082F04LogP2_exact hBridge19
theorem q11EdgeS004G005082F04LogP4_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F04LogP4 := by
  have hBridge1 : q11EdgeS004G005082F04LogP4 = N3.frac (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441) (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641) := rfl
  have hBridge2 : q11EdgeS004G005082F04LogP3 = N3.frac (1056981533493448837861215462171956302383144075428137504615131629788569) (44132113435914917002811735808221765603526485368025953438814155226715037081) := rfl
  have hBridge3 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt4 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge8 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge10 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge9.trans hBridge8
  have hInt11 : (44132113435914917002811735808221765603526485368025953438814155226715037081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1056981533493448837861215462171956302383144075428137504615131629788569 : Int) * (101864408244853151177289 : Int) * (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 : Int) = (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441 : Int) * 44132113435914917002811735808221765603526485368025953438814155226715037081 * 3533878186980766465202761 := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogP3 * (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441) (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441 : Int) * 155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 = (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441 : Int) * 155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 := rfl
  have hBridge19 : (q11EdgeS004G005082F04LogP3 * (q11EdgeS004G005082F04LogY ^ 2)) = q11EdgeS004G005082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 3 q11EdgeS004G005082F04LogP3 q11EdgeS004G005082F04LogP4 q11EdgeS004G005082F04LogP3_exact hBridge19
theorem q11EdgeS004G005082F04LogP5_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F04LogP5 := by
  have hBridge1 : q11EdgeS004G005082F04LogP5 = N3.frac (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449) (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801) := rfl
  have hBridge2 : q11EdgeS004G005082F04LogP4 = N3.frac (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441) (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641) := rfl
  have hBridge3 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt4 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge8 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge10 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge9.trans hBridge8
  have hInt11 : (155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107668798435047596959094884113719480562429792968020170498984023365358838241360654944504609441 : Int) * (101864408244853151177289 : Int) * (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 : Int) = (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449 : Int) * 155957513016540531044706442479465582592258060666555214743086700945852817137600992474200256298580641 * 3533878186980766465202761 := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogP4 * (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449) (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449 : Int) * 551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 = (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449 : Int) * 551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 := rfl
  have hBridge19 : (q11EdgeS004G005082F04LogP4 * (q11EdgeS004G005082F04LogY ^ 2)) = q11EdgeS004G005082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 4 q11EdgeS004G005082F04LogP4 q11EdgeS004G005082F04LogP5 q11EdgeS004G005082F04LogP4_exact hBridge19
theorem q11EdgeS004G005082F04LogP6_exact : (q11EdgeS004G005082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F04LogP6 := by
  have hBridge1 : q11EdgeS004G005082F04LogP6 = N3.frac (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761) (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561) := rfl
  have hBridge2 : q11EdgeS004G005082F04LogP5 = N3.frac (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449) (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801) := rfl
  have hBridge3 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hInt4 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge8 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge10 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge9.trans hBridge8
  have hInt11 : (551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10967618439020494496354567142236193466064447957681337613868068685311254192284078537931792857536948838109476294185449 : Int) * (101864408244853151177289 : Int) * (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 : Int) = (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761 : Int) * 551134853344921538606789932310533444429029110583957488664821425108959266420914334121344860554213333898911463958360574349801 * 3533878186980766465202761 := rfl
  have hBridge15 : (q11EdgeS004G005082F04LogP5 * (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761) (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761 : Int) * 1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 = (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761 : Int) * 1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 := rfl
  have hBridge19 : (q11EdgeS004G005082F04LogP5 * (q11EdgeS004G005082F04LogY ^ 2)) = q11EdgeS004G005082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04LogY ^ 2) 5 q11EdgeS004G005082F04LogP5 q11EdgeS004G005082F04LogP6 q11EdgeS004G005082F04LogP5_exact hBridge19
def q11EdgeS004G005082F04LogPositive : QI := ⟨((1048935111463 : Rat) / 274877906944), ((4195740446295 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082F04LogPositive_exact : logPos q11EdgeS004G005082F04LogArgument q11EdgeS004G005082F04LogK = q11EdgeS004G005082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082F04LogArgument q11EdgeS004G005082F04LogK q11EdgeS004G005082F04LogDown q11EdgeS004G005082F04LogUp q11EdgeS004G005082F04LogY q11EdgeS004G005082F04LogH0 q11EdgeS004G005082F04LogP6 q11EdgeS004G005082F04LogPositive
    q11EdgeS004G005082F04LogDown_exact q11EdgeS004G005082F04LogUp_exact q11EdgeS004G005082F04LogY_exact q11EdgeS004G005082F04LogH0_exact q11EdgeS004G005082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04LogDown = N3.frac (780349587043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F04LogUp = N3.frac (195087396761) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G005082F04LogY = N3.frac (-319162040733) (1879861214819) := rfl
  have hBridge7 : q11EdgeS004G005082F04LogH0 = N3.frac (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356) (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055) := rfl
  have hBridge8 : q11EdgeS004G005082F04LogP6 = N3.frac (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761) (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (780349587043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780349587042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1879861214819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1879861214818 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-319162040733 : Int) * 1 < (0 : Int) * 1879861214819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319162040732 rfl
  have hBridge16 : q11EdgeS004G005082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082F04LogY) = N3.frac (319162040733) (1879861214819) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-319162040733) (1879861214819))
  have hInt18 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-319162040733 : Int) * (30608813126561305100570840645369794184724967070093362088700701544030128156061098060632217122371288126362723918350535508434356 : Int) * (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) = (-9769171261888344342730031303609566259433016466427221297066811265241419755523982360064206984942365106535858942361426980115288794728622948 : Int) * 1879861214819 * 30312416933970684623373446277079339443596601082117661876565178380992759653150288376673967330481733364440130517709831589239055 := rfl
  have hBridge22 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0) = N3.frac (-9769171261888344342730031303609566259433016466427221297066811265241419755523982360064206984942365106535858942361426980115288794728622948) (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9769171261888344342730031303609566259433016466427221297066811265241419755523982360064206984942365106535858942361426980115288794728622948 : Int) * (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) = (-19538342523776688685460062607219132518866032932854442594133622530482839511047964720128413969884730213071717884722853960230577589457245896 : Int) * 1 * 56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) = N3.frac (-19538342523776688685460062607219132518866032932854442594133622530482839511047964720128413969884730213071717884722853960230577589457245896) (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3661299356235635252038453962863256753809066874462500952709750591167760713864665005327945231159946156678664723699877845649270876042635130230643631084981036513459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319162040733 : Int) * (1117209962146162707442723676486219870375925091547422663603693489352353784142479861984791085451554135678915287753996880749893108719643067761 : Int) * (3661299356235635252038453962863256753809066874462500952709750591167760713864665005327945231159946156678664723699877845649270876042635130230643631084981036513459 : Int) = (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * 1879861214819 * 1947643436320461941129232550397422740290431701073777986639351143137172108086975536059287123058537662288149309242508559666286282385071148639205000561 := rfl
  have hBridge32 : ((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) = N3.frac (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813) (3661299356235635252038453962863256753809066874462500952709750591167760713864665005327945231159946156678664723699877845649270876042635130230643631084981036513459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1879861214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-319162040733 : Int) * (-319162040733 : Int) * (3533878186980766465202761 : Int) = (101864408244853151177289 : Int) * 1879861214819 * 1879861214819 := rfl
  have hBridge37 : (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) = N3.frac (101864408244853151177289) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082F04LogY ^ 2) = (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogY) := pow_two q11EdgeS004G005082F04LogY
  have hBridge39 : (q11EdgeS004G005082F04LogY ^ 2) = N3.frac (101864408244853151177289) (3533878186980766465202761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3533878186980766465202761 - (101864408244853151177289 : Int) * 1) * (3533878186980766465202761 : Int) = (3432013778735913314025472 : Int) * 1 * 3533878186980766465202761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2)) = N3.frac (3432013778735913314025472) (3533878186980766465202761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3661299356235635252038453962863256753809066874462500952709750591167760713864665005327945231159946156678664723699877845649270876042635130230643631084981036513459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3533878186980766465202761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3555762019463751033645129709927572463304558966019799863351867711378510870603156714764298709935737863534380338491119310501754908253261223972023366489085436755968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3432013778735913314025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * 3533878186980766465202761 * (3555762019463751033645129709927572463304558966019799863351867711378510870603156714764298709935737863534380338491119310501754908253261223972023366489085436755968 : Int) = (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * 3661299356235635252038453962863256753809066874462500952709750591167760713864665005327945231159946156678664723699877845649270876042635130230643631084981036513459 * (3432013778735913314025472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))) = N3.frac (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813) (3555762019463751033645129709927572463304558966019799863351867711378510870603156714764298709935737863534380338491119310501754908253261223972023366489085436755968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3555762019463751033645129709927572463304558966019799863351867711378510870603156714764298709935737863534380338491119310501754908253261223972023366489085436755968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * (1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 : Int) = (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * 1 * 3555762019463751033645129709927572463304558966019799863351867711378510870603156714764298709935737863534380338491119310501754908253261223972023366489085436755968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2)))) = N3.frac (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813) (1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G005082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G005082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((195087396761 : Int) * 1099511627776 - (780349587043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082F04LogUp - q11EdgeS004G005082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (780349587043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780349587043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (780349587043 : Int) = (1 : Int) * 1099511627776 * (780349587043 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082F04LogUp - q11EdgeS004G005082F04LogDown) / q11EdgeS004G005082F04LogDown) = N3.frac (1) (780349587043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19538342523776688685460062607219132518866032932854442594133622530482839511047964720128413969884730213071717884722853960230577589457245896 : Int) * 1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 - (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * 56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045) * (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) = (-33527930397243112909995858639260169082492823538342899831379470847726530626720687321485255041304350360560076487352115521966883555203010312817890329346112016716171 : Int) * 56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 * 1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) = N3.frac (-33527930397243112909995858639260169082492823538342899831379470847726530626720687321485255041304350360560076487352115521966883555203010312817890329346112016716171) (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33527930397243112909995858639260169082492823538342899831379470847726530626720687321485255041304350360560076487352115521966883555203010312817890329346112016716171 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120) * (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 : Int) = (35585596910550488851565169334469249559893426598777641399913151128587801887524678295179906126213911711022379614239660463175605577340646982475766888808545629768180055552005698149 : Int) * 97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogK : Rat) * L2.lo)) = N3.frac (35585596910550488851565169334469249559893426598777641399913151128587801887524678295179906126213911711022379614239660463175605577340646982475766888808545629768180055552005698149) (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19538342523776688685460062607219132518866032932854442594133622530482839511047964720128413969884730213071717884722853960230577589457245896 : Int) * 1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 + (356571011445806970132480136299158420582114984091015266162249378017922840243908847186422110641384204749708569679397568537452327950574718269957361108813 : Int) * 56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045) * (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) = (-33527930358020301650957091924687354089585397274310251581367791569879099044749174894655281850797918190007813964884172857233151016083254238254671319650802294746741 : Int) * 56983136921594158505427930200336999921685570040809037832375699458326484780814390188154499688571709730965267810816919405086831340099556045 * 1777881009731875516822564854963786231652279483009899931675933855689255435301578357382149354967868931767190169245559655250877454126630611986011683244542718377984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) = N3.frac (-33527930358020301650957091924687354089585397274310251581367791569879099044749174894655281850797918190007813964884172857233151016083254238254671319650802294746741) (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (780349587043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-33527930358020301650957091924687354089585397274310251581367791569879099044749174894655281850797918190007813964884172857233151016083254238254671319650802294746741 : Int) * 780349587043 + (1 : Int) * 97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120) * (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) = (-33527930357894994407692202566881042051853343185174945810093350762009003500859952665138871209336513076275893233622578855948368841932436591331921650992936513334901 : Int) * 97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 * 780349587043 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogUp - q11EdgeS004G005082F04LogDown) / q11EdgeS004G005082F04LogDown)) = N3.frac (-33527930357894994407692202566881042051853343185174945810093350762009003500859952665138871209336513076275893233622578855948368841932436591331921650992936513334901) (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-33527930357894994407692202566881042051853343185174945810093350762009003500859952665138871209336513076275893233622578855948368841932436591331921650992936513334901 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120) * (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 : Int) = (35585596914303017853076777153605930730470564236422028023079366292306101190895515776556920107615103245276481609790668059525482693460185137813935818692022230924095683553285442971 : Int) * 97783455535253153425241067023008242740875371565544496242176362062909048941586809656018214523232791247195459308505781038798259976964683659230642578449849510789120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogUp - q11EdgeS004G005082F04LogDown) / q11EdgeS004G005082F04LogDown)) + ((q11EdgeS004G005082F04LogK : Rat) * L2.hi)) = N3.frac (35585596914303017853076777153605930730470564236422028023079366292306101190895515776556920107615103245276481609790668059525482693460185137813935818692022230924095683553285442971) (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4195740445852 : Int) * 9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 ≤ (35585596910550488851565169334469249559893426598777641399913151128587801887524678295179906126213911711022379614239660463175605577340646982475766888808545629768180055552005698149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341460603011024318046806246868834179493816068014007221135354426968305660251860181756027472009635073708686556291949348527654975010905701571157395636402185043891393434300186624 rfl
  have hInt115 : (35585596910550488851565169334469249559893426598777641399913151128587801887524678295179906126213911711022379614239660463175605577340646982475766888808545629768180055552005698149 : Int) * 1099511627776 < ((4195740445852 : Int)+1) * 9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7983896408331325061038836283859338384142522315235704410847101977041422670511652396828473272164634721441637245559874557302562384242470654480348892744206326956108606565699813375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogK : Rat) * L2.lo))) = N3.frac (4195740445852) 1099511627776 := root129_rdn_cert (4195740445852 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4195740446295 : Int)-1) * 9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 < (35585596914303017853076777153605930730470564236422028023079366292306101190895515776556920107615103245276481609790668059525482693460185137813935818692022230924095683553285442971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5482932318368476540094524556614282389407040938206611553851227622304746379972029088141391680660932750683838437380326933737547958229020166254745674356155196448269033809427562495 rfl
  have hInt119 : (35585596914303017853076777153605930730470564236422028023079366292306101190895515776556920107615103245276481609790668059525482693460185137813935818692022230924095683553285442971 : Int) * 1099511627776 ≤ (4195740446295 : Int) * 9325357011342349379085642530728172563636338383249711631982456404009728330763512578584500744174269795150323801851823905830217359253376356051506288380608512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3842424692973872838991117974113890174229297445043100078131228781704981950791483490443109063513337044466485364471496972092669401024356189796760614024453315551730966190572437504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogUp - q11EdgeS004G005082F04LogDown) / q11EdgeS004G005082F04LogDown)) + ((q11EdgeS004G005082F04LogK : Rat) * L2.hi))) = N3.frac (4195740446295) 1099511627776 := root129_rup_cert (4195740446295 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082F04LogPositive.lo = N3.frac (1048935111463) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G005082F04LogPositive.hi = N3.frac (4195740446295) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4195740445852 : Int) * 274877906944 = (1048935111463 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogK : Rat) * L2.lo))) = q11EdgeS004G005082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4195740446295 : Int) * 1099511627776 = (4195740446295 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082F04LogY * q11EdgeS004G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F04LogY) * q11EdgeS004G005082F04LogP6) / ((1 : Rat) - (q11EdgeS004G005082F04LogY ^ 2))))) + ((q11EdgeS004G005082F04LogUp - q11EdgeS004G005082F04LogDown) / q11EdgeS004G005082F04LogDown)) + ((q11EdgeS004G005082F04LogK : Rat) * L2.hi))) = q11EdgeS004G005082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082F04LogValue : QI := ⟨((1048935111463 : Rat) / 274877906944), ((4195740446295 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082F04LogValue_exact : logI q11EdgeS004G005082F04LogArgument = q11EdgeS004G005082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082F04LogArgument q11EdgeS004G005082F04LogK q11EdgeS004G005082F04LogPositive q11EdgeS004G005082F04LogValue q11EdgeS004G005082F04LogK_exact q11EdgeS004G005082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04LogArgument = N3.frac (2127790371335523066905637922285607295482681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (2127790371335523066905637922285607295482681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2127790371335523066905637922285607295482680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F04LogPositive.lo = N3.frac (1048935111463) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G005082F04LogPositive.hi = N3.frac (4195740446295) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082F04LogValue.lo = N3.frac (1048935111463) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G005082F04LogValue.hi = N3.frac (4195740446295) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1048935111463 : Int) * 274877906944 = (1048935111463 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G005082F04LogPositive.lo = q11EdgeS004G005082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4195740446295 : Int) * 1099511627776 = (4195740446295 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082F04LogPositive.hi = q11EdgeS004G005082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082F04AtanMagnitude : Rat := ((1452773842704185610709 : Rat) / 131295595090000000000)
def q11EdgeS004G005082F04AtanReduced : Rat := ((131295595090000000000 : Rat) / 1452773842704185610709)
def q11EdgeS004G005082F04AtanRatio : Rat := ((131295595090000000000 : Rat) / 1452773842704185610709)
def q11EdgeS004G005082F04AtanDown : Rat := ((99369240575 : Rat) / 1099511627776)
def q11EdgeS004G005082F04AtanUp : Rat := ((48520137 : Rat) / 536870912)
def q11EdgeS004G005082F04AtanIndex : Nat := 0
theorem q11EdgeS004G005082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082F04AtanArgument = q11EdgeS004G005082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082F04AtanArgument = N3.frac (1452773842704185610709) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (1452773842704185610709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452773842704185610709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082F04AtanMagnitude = N3.frac (1452773842704185610709) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1452773842704185610709 : Int) * 131295595090000000000 = (1452773842704185610709 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082F04AtanArgument = q11EdgeS004G005082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082F04AtanMagnitude = q11EdgeS004G005082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G005082F04AtanMagnitude = N3.frac (1452773842704185610709) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (1452773842704185610709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321478247614185610708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (1452773842704185610709 : Int) = (131295595090000000000 : Int) * 1 * (1452773842704185610709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082F04AtanMagnitude) = N3.frac (131295595090000000000) (1452773842704185610709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082F04AtanReduced = N3.frac (131295595090000000000) (1452773842704185610709) := rfl
  have hInt14 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 1452773842704185610709 = (131295595090000000000 : Int) * 1452773842704185610709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082F04AtanMagnitude) = q11EdgeS004G005082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082F04AtanIndex_exact : atIdx q11EdgeS004G005082F04AtanReduced = q11EdgeS004G005082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G005082F04AtanReduced = N3.frac (131295595090000000000) (1452773842704185610709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1452773842704185610709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452773842704185610708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131295595090000000000 : Int) * 8 < (1 : Int) * 1452773842704185610709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402409081984185610708 rfl
  have hBridge13 : q11EdgeS004G005082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G005082F04AtanIndex]
theorem q11EdgeS004G005082F04AtanRatio_exact : (q11EdgeS004G005082F04AtanReduced - (q11EdgeS004G005082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082F04AtanReduced * ((q11EdgeS004G005082F04AtanIndex : Rat) / 4)) = q11EdgeS004G005082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G005082F04AtanReduced = N3.frac (131295595090000000000) (1452773842704185610709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G005082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G005082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G005082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 1 - (0 : Int) * 1452773842704185610709) * (1452773842704185610709 : Int) = (131295595090000000000 : Int) * 1452773842704185610709 * 1 := rfl
  have hBridge16 : (q11EdgeS004G005082F04AtanReduced - ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (131295595090000000000) (1452773842704185610709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1452773842704185610709 * 1 := rfl
  have hBridge22 : (q11EdgeS004G005082F04AtanReduced * ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082F04AtanReduced * ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131295595090000000000 : Int) * 1 * (1452773842704185610709 : Int) = (131295595090000000000 : Int) * 1452773842704185610709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F04AtanReduced - ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F04AtanReduced * ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131295595090000000000) (1452773842704185610709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082F04AtanRatio = N3.frac (131295595090000000000) (1452773842704185610709) := rfl
  have hInt35 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1452773842704185610709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131295595090000000000 : Int) * 1452773842704185610709 = (131295595090000000000 : Int) * 1452773842704185610709 := rfl
  have hBridge38 : ((q11EdgeS004G005082F04AtanReduced - ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F04AtanReduced * ((q11EdgeS004G005082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082F04AtanDown_exact : rdn q11EdgeS004G005082F04AtanRatio = q11EdgeS004G005082F04AtanDown := by
  have hBridge1 : q11EdgeS004G005082F04AtanRatio = N3.frac (131295595090000000000) (1452773842704185610709) := rfl
  have hInt2 : 0 < (1452773842704185610709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99369240575 : Int) * 1452773842704185610709 ≤ (131295595090000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485064709844082682325 rfl
  have hInt4 : (131295595090000000000 : Int) * 1099511627776 < ((99369240575 : Int)+1) * 1452773842704185610709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967709132860102928383 rfl
  have hBridge5 : (rdn q11EdgeS004G005082F04AtanRatio) = N3.frac (99369240575) 1099511627776 := root129_rdn_cert (99369240575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99369240575 : Int) * 1099511627776 = (99369240575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082F04AtanRatio) = q11EdgeS004G005082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082F04AtanUp_exact : rup q11EdgeS004G005082F04AtanRatio = q11EdgeS004G005082F04AtanUp := by
  have hBridge1 : q11EdgeS004G005082F04AtanRatio = N3.frac (131295595090000000000) (1452773842704185610709) := rfl
  have hInt2 : 0 < (1452773842704185610709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99369240576 : Int)-1) * 1452773842704185610709 < (131295595090000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485064709844082682324 rfl
  have hInt4 : (131295595090000000000 : Int) * 1099511627776 ≤ (99369240576 : Int) * 1452773842704185610709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967709132860102928384 rfl
  have hBridge5 : (rup q11EdgeS004G005082F04AtanRatio) = N3.frac (99369240576) 1099511627776 := root129_rup_cert (99369240576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F04AtanUp = N3.frac (48520137) (536870912) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99369240576 : Int) * 536870912 = (48520137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082F04AtanRatio) = q11EdgeS004G005082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082F04AtanH0 : Rat := ((162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G005082F04AtanH1 : Rat := ((44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G005082F04AtanH2 : Rat := ((110666057802357219200557522094585922443913488118804438031907757182181105263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G005082F04AtanH3 : Rat := ((13070512532932867343795979055163450274727828634909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G005082F04AtanH4 : Rat := ((1200846891091713716799301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G005082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F04AtanP1 : Rat := ((9874245972452226330625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082F04AtanP2 : Rat := ((97500733524489012831417001639110551812890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082F04AtanP3 : Rat := ((962746225315323397263901233338185016271627126917874968918212890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082F04AtanP4 : Rat := ((9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082F04AtanP5 : Rat := ((93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082F04AtanP6 : Rat := ((926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082F04AtanH6_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 6 0 = q11EdgeS004G005082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082F04AtanH5_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 5 1 = q11EdgeS004G005082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9874245972452226330625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH6)) = q11EdgeS004G005082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F04AtanDown ^ 2) 5 0 q11EdgeS004G005082F04AtanH6 q11EdgeS004G005082F04AtanH5 q11EdgeS004G005082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e30ab5f29b6b094f : q11EdgeS004G005082F04AtanH4 = N3.frac (1200846891091713716799301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanH4_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 4 2 = q11EdgeS004G005082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH4 = N3.frac (1200846891091713716799301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e30ab5f29b6b094f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9874245972452226330625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-897658724768384211875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH5) = N3.frac (-897658724768384211875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-897658724768384211875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200846891091713716799301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH5)) = N3.frac (1200846891091713716799301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200846891091713716799301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200846891091713716799301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH5)) = q11EdgeS004G005082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F04AtanDown ^ 2) 4 1 q11EdgeS004G005082F04AtanH5 q11EdgeS004G005082F04AtanH4 q11EdgeS004G005082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87f20db088effc52 : q11EdgeS004G005082F04AtanH3 = N3.frac (13070512532932867343795979055163450274727828634909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanH3_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 3 3 = q11EdgeS004G005082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH3 = N3.frac (13070512532932867343795979055163450274727828634909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87f20db088effc52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F04AtanH4 = N3.frac (1200846891091713716799301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e30ab5f29b6b094f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-9874245972452226330625 : Int) * (1200846891091713716799301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-11857457577894131433883491326156700310794893125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH4) = N3.frac (-11857457577894131433883491326156700310794893125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-11857457577894131433883491326156700310794893125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13070512532932867343795979055163450274727828634909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH4)) = N3.frac (13070512532932867343795979055163450274727828634909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13070512532932867343795979055163450274727828634909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13070512532932867343795979055163450274727828634909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH4)) = q11EdgeS004G005082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F04AtanDown ^ 2) 3 2 q11EdgeS004G005082F04AtanH4 q11EdgeS004G005082F04AtanH3 q11EdgeS004G005082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5464bb19370e284 : q11EdgeS004G005082F04AtanH2 = N3.frac (110666057802357219200557522094585922443913488118804438031907757182181105263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanH2_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 2 4 = q11EdgeS004G005082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH2 = N3.frac (110666057802357219200557522094585922443913488118804438031907757182181105263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5464bb19370e284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F04AtanH3 = N3.frac (13070512532932867343795979055163450274727828634909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87f20db088effc52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-9874245972452226330625 : Int) * (13070512532932867343795979055163450274727828634909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-129061455736198712638044090443588810643599476871911265950686699850788125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH3) = N3.frac (-129061455736198712638044090443588810643599476871911265950686699850788125) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-129061455736198712638044090443588810643599476871911265950686699850788125 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110666057802357219200557522094585922443913488118804438031907757182181105263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH3)) = N3.frac (110666057802357219200557522094585922443913488118804438031907757182181105263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110666057802357219200557522094585922443913488118804438031907757182181105263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110666057802357219200557522094585922443913488118804438031907757182181105263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH3)) = q11EdgeS004G005082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F04AtanDown ^ 2) 2 3 q11EdgeS004G005082F04AtanH3 q11EdgeS004G005082F04AtanH2 q11EdgeS004G005082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_637a7b6c9ab0ef5c : q11EdgeS004G005082F04AtanH1 = N3.frac (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanH1_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 1 5 = q11EdgeS004G005082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH1 = N3.frac (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_637a7b6c9ab0ef5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F04AtanH2 = N3.frac (110666057802357219200557522094585922443913488118804438031907757182181105263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5464bb19370e284
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-9874245972452226330625 : Int) * (110666057802357219200557522094585922443913488118804438031907757182181105263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-218548775108418209808184065882262594374158822371833281757840048780968138103331400300658673115875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH2) = N3.frac (-218548775108418209808184065882262594374158822371833281757840048780968138103331400300658673115875) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-218548775108418209808184065882262594374158822371833281757840048780968138103331400300658673115875 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH2)) = N3.frac (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH2)) = q11EdgeS004G005082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F04AtanDown ^ 2) 1 4 q11EdgeS004G005082F04AtanH2 q11EdgeS004G005082F04AtanH1 q11EdgeS004G005082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12bf3f98e68f8e8b : q11EdgeS004G005082F04AtanH0 = N3.frac (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanH0_exact : hsum (-q11EdgeS004G005082F04AtanDown ^ 2) 0 6 = q11EdgeS004G005082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge8 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (-9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F04AtanH0 = N3.frac (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12bf3f98e68f8e8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F04AtanH1 = N3.frac (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_637a7b6c9ab0ef5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-9874245972452226330625 : Int) * (44637178979230693520487271763678331812282636147117874887130033715485646103290120150181545152552221 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-440758484757297854812666822305914025972816704249510058363656794284912986243616573817474378066656867820835258756524068125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH1) = N3.frac (-440758484757297854812666822305914025972816704249510058363656794284912986243616573817474378066656867820835258756524068125) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-440758484757297854812666822305914025972816704249510058363656794284912986243616573817474378066656867820835258756524068125 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH1)) = N3.frac (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F04AtanDown ^ 2)) * q11EdgeS004G005082F04AtanH1)) = q11EdgeS004G005082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F04AtanDown ^ 2) 0 5 q11EdgeS004G005082F04AtanH1 q11EdgeS004G005082F04AtanH0 q11EdgeS004G005082F04AtanH1_exact hBridge33
theorem q11EdgeS004G005082F04AtanP0_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b88566bc14ac2f06 : q11EdgeS004G005082F04AtanP1 = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanP1_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP1 = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b88566bc14ac2f06
  have hBridge2 : q11EdgeS004G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge10 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9874245972452226330625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04AtanP0 * (q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9874245972452226330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9874245972452226330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F04AtanP0 * (q11EdgeS004G005082F04AtanDown ^ 2)) = q11EdgeS004G005082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04AtanDown ^ 2) 0 q11EdgeS004G005082F04AtanP0 q11EdgeS004G005082F04AtanP1 q11EdgeS004G005082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab8e11dc901e6c9d : q11EdgeS004G005082F04AtanP2 = N3.frac (97500733524489012831417001639110551812890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanP2_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP2 = N3.frac (97500733524489012831417001639110551812890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab8e11dc901e6c9d
  have hBridge2 : q11EdgeS004G005082F04AtanP1 = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b88566bc14ac2f06
  have hBridge3 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge10 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9874245972452226330625 : Int) * (9874245972452226330625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97500733524489012831417001639110551812890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04AtanP1 * (q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (97500733524489012831417001639110551812890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97500733524489012831417001639110551812890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97500733524489012831417001639110551812890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F04AtanP1 * (q11EdgeS004G005082F04AtanDown ^ 2)) = q11EdgeS004G005082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04AtanDown ^ 2) 1 q11EdgeS004G005082F04AtanP1 q11EdgeS004G005082F04AtanP2 q11EdgeS004G005082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0053ccddb791499 : q11EdgeS004G005082F04AtanP3 = N3.frac (962746225315323397263901233338185016271627126917874968918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanP3_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP3 = N3.frac (962746225315323397263901233338185016271627126917874968918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0053ccddb791499
  have hBridge2 : q11EdgeS004G005082F04AtanP2 = N3.frac (97500733524489012831417001639110551812890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab8e11dc901e6c9d
  have hBridge3 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge10 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97500733524489012831417001639110551812890625 : Int) * (9874245972452226330625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (962746225315323397263901233338185016271627126917874968918212890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04AtanP2 * (q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (962746225315323397263901233338185016271627126917874968918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (962746225315323397263901233338185016271627126917874968918212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (962746225315323397263901233338185016271627126917874968918212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F04AtanP2 * (q11EdgeS004G005082F04AtanDown ^ 2)) = q11EdgeS004G005082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04AtanDown ^ 2) 2 q11EdgeS004G005082F04AtanP2 q11EdgeS004G005082F04AtanP3 q11EdgeS004G005082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74015ec5542516cf : q11EdgeS004G005082F04AtanP4 = N3.frac (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanP4_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP4 = N3.frac (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74015ec5542516cf
  have hBridge2 : q11EdgeS004G005082F04AtanP3 = N3.frac (962746225315323397263901233338185016271627126917874968918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0053ccddb791499
  have hBridge3 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge10 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (962746225315323397263901233338185016271627126917874968918212890625 : Int) * (9874245972452226330625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04AtanP3 * (q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F04AtanP3 * (q11EdgeS004G005082F04AtanDown ^ 2)) = q11EdgeS004G005082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04AtanDown ^ 2) 3 q11EdgeS004G005082F04AtanP3 q11EdgeS004G005082F04AtanP4 q11EdgeS004G005082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_59a81ce8dab08c37 : q11EdgeS004G005082F04AtanP5 = N3.frac (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanP5_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP5 = N3.frac (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_59a81ce8dab08c37
  have hBridge2 : q11EdgeS004G005082F04AtanP4 = N3.frac (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74015ec5542516cf
  have hBridge3 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge10 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9506393037813415678107850757825268730235807945460633540544570595608802153759918212890625 : Int) * (9874245972452226330625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04AtanP4 * (q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F04AtanP4 * (q11EdgeS004G005082F04AtanDown ^ 2)) = q11EdgeS004G005082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04AtanDown ^ 2) 4 q11EdgeS004G005082F04AtanP4 q11EdgeS004G005082F04AtanP5 q11EdgeS004G005082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0dc3f10cc770d7f0 : q11EdgeS004G005082F04AtanP6 = N3.frac (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanP6_exact : (q11EdgeS004G005082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G005082F04AtanP6 = N3.frac (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0dc3f10cc770d7f0
  have hBridge2 : q11EdgeS004G005082F04AtanP5 = N3.frac (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_59a81ce8dab08c37
  have hBridge3 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99369240575 : Int) * (99369240575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9874245972452226330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F04AtanDown ^ 2) = (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanDown) := pow_two q11EdgeS004G005082F04AtanDown
  have hBridge10 : (q11EdgeS004G005082F04AtanDown ^ 2) = N3.frac (9874245972452226330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93868463166177004688087501772541866730564927998409348840448207321588128879227236404631137243428134918212890625 : Int) * (9874245972452226330625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F04AtanP5 * (q11EdgeS004G005082F04AtanDown ^ 2)) = N3.frac (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F04AtanP5 * (q11EdgeS004G005082F04AtanDown ^ 2)) = q11EdgeS004G005082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F04AtanDown ^ 2) 5 q11EdgeS004G005082F04AtanP5 q11EdgeS004G005082F04AtanP6 q11EdgeS004G005082F04AtanP5_exact hBridge19
def q11EdgeS004G005082F04AtanSeries : QI := ⟨((253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Rat) / (819 * 2 ^ 520)), ((253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G005082F04AtanShifted : QI := ⟨((253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Rat) / (819 * 2 ^ 520)), ((253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G005082F04AtanPositive : QI := ⟨((396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687 : Rat) / (78105926513671875 * 2 ^ 520)), ((396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G005082F04AtanValue : QI := ⟨((814004404821 : Rat) / 549755813888), ((407002202411 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_feb28139312cba59 : q11EdgeS004G005082F04AtanSeries.lo = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82fddf9770fddfee : q11EdgeS004G005082F04AtanSeries.hi = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanSeries_exact : atser q11EdgeS004G005082F04AtanRatio = q11EdgeS004G005082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082F04AtanRatio q11EdgeS004G005082F04AtanDown q11EdgeS004G005082F04AtanUp q11EdgeS004G005082F04AtanH0 q11EdgeS004G005082F04AtanP6 q11EdgeS004G005082F04AtanSeries
    q11EdgeS004G005082F04AtanDown_exact q11EdgeS004G005082F04AtanUp_exact q11EdgeS004G005082F04AtanH0_exact q11EdgeS004G005082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04AtanDown = N3.frac (99369240575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F04AtanUp = N3.frac (48520137) (536870912) := rfl
  have hBridge6 : q11EdgeS004G005082F04AtanH0 = N3.frac (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12bf3f98e68f8e8b
  have hBridge7 : q11EdgeS004G005082F04AtanP6 = N3.frac (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0dc3f10cc770d7f0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99369240575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99369240575 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (99369240575 : Int) * (162240983834717943293510241013883834056798648243991571249967882667775887200817378687850182878582026512641064575526568014563 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (16121763353796773344402026975534854621493403091691999741810311993837594935442085439473862652019563407405658224429609794343210850493725 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanH0) = N3.frac (16121763353796773344402026975534854621493403091691999741810311993837594935442085439473862652019563407405658224429609794343210850493725) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99369240575 : Int) * (926880294358903445839421327200411621341161341343514678116976567482623981606127472411733295976525201639852467542333662509918212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) = N3.frac (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) / (13 : Rat)) = N3.frac (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((16121763353796773344402026975534854621493403091691999741810311993837594935442085439473862652019563407405658224429609794343210850493725 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanH0) - ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) / (13 : Rat))) = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((16121763353796773344402026975534854621493403091691999741810311993837594935442085439473862652019563407405658224429609794343210850493725 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (92103390954376691902813940681363493640075665477853403765849532525818584560483655700198201340629012314300884354721532706868921220302581787109375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (253370207689589944552212767572806981903632913438491170570415295681925609011358933364027123449446492747028233646540396006455073422702764279651744471040875583425 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanH0) + ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) / (13 : Rat))) = N3.frac (253370207689589944552212767572806981903632913438491170570415295681925609011358933364027123449446492747028233646540396006455073422702764279651744471040875583425) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48520137 : Int) * 1099511627776 - (99369240575 : Int) * 536870912) * (1099511627776 : Int) = (1 : Int) * 536870912 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G005082F04AtanUp - q11EdgeS004G005082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((253370207689589944552212767572806981903632913438491170570415295681925609011358933364027123449446492747028233646540396006455073422702764279651744471040875583425 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanH0) + ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F04AtanUp - q11EdgeS004G005082F04AtanDown)) = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082F04AtanSeries.lo = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feb28139312cba59
  have hBridge52 : q11EdgeS004G005082F04AtanSeries.hi = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fddf9770fddfee
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanH0) - ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) / (13 : Rat))) = q11EdgeS004G005082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanH0) + ((q11EdgeS004G005082F04AtanDown * q11EdgeS004G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F04AtanUp - q11EdgeS004G005082F04AtanDown)) = q11EdgeS004G005082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51527b65b60f8a6c : q11EdgeS004G005082F04AtanShifted.lo = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bd8eb75fcd5c449 : q11EdgeS004G005082F04AtanShifted.hi = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanShifted_exact : atanS q11EdgeS004G005082F04AtanReduced = q11EdgeS004G005082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082F04AtanReduced q11EdgeS004G005082F04AtanRatio q11EdgeS004G005082F04AtanIndex q11EdgeS004G005082F04AtanSeries q11EdgeS004G005082F04AtanShifted
    q11EdgeS004G005082F04AtanIndex_exact q11EdgeS004G005082F04AtanRatio_exact q11EdgeS004G005082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04AtanSeries.lo = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feb28139312cba59
  have hBridge5 : q11EdgeS004G005082F04AtanSeries.hi = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fddf9770fddfee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G005082F04AtanSeries.lo) = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G005082F04AtanSeries.hi) = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G005082F04AtanShifted.lo = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51527b65b60f8a6c
  have hBridge17 : q11EdgeS004G005082F04AtanShifted.hi = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bd8eb75fcd5c449
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G005082F04AtanSeries.lo) = q11EdgeS004G005082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G005082F04AtanSeries.hi) = q11EdgeS004G005082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G005082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_22d36e557825ed40 : q11EdgeS004G005082F04AtanPositive.lo = N3.frac (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d46c3671f35a6bb8 : q11EdgeS004G005082F04AtanPositive.hi = N3.frac (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F04AtanPositive_exact : atanP q11EdgeS004G005082F04AtanMagnitude = q11EdgeS004G005082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082F04AtanMagnitude q11EdgeS004G005082F04AtanReduced q11EdgeS004G005082F04AtanShifted q11EdgeS004G005082F04AtanPositive
    q11EdgeS004G005082F04AtanReduced_exact q11EdgeS004G005082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04AtanMagnitude = N3.frac (1452773842704185610709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (1452773842704185610709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321478247614185610708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082F04AtanShifted.lo = N3.frac (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51527b65b60f8a6c
  have hBridge24 : q11EdgeS004G005082F04AtanShifted.hi = N3.frac (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bd8eb75fcd5c449
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (253370207692146656614921565210308510034833516642899272449257907054479258561292112818120511492325023445437233570920294263043505446854136171733081576706727237569 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F04AtanShifted.hi) = N3.frac (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (253370207689578339524952516109627227347107061638292521036565086153051111970260680222372502508828267773659314390988794095026378509581698795577986345735699802175 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F04AtanShifted.lo) = N3.frac (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082F04AtanPositive.lo = N3.frac (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22d36e557825ed40
  have hBridge46 : q11EdgeS004G005082F04AtanPositive.hi = N3.frac (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d46c3671f35a6bb8
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F04AtanShifted.hi) = q11EdgeS004G005082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F04AtanShifted.lo) = q11EdgeS004G005082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082F04AtanValue_exact : atanI q11EdgeS004G005082F04AtanArgument = q11EdgeS004G005082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082F04AtanArgument q11EdgeS004G005082F04AtanMagnitude q11EdgeS004G005082F04AtanPositive q11EdgeS004G005082F04AtanValue
    q11EdgeS004G005082F04AtanMagnitude_exact q11EdgeS004G005082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04AtanArgument = N3.frac (1452773842704185610709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (1452773842704185610709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452773842704185610709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F04AtanPositive.lo = N3.frac (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22d36e557825ed40
  have hBridge10 : q11EdgeS004G005082F04AtanPositive.hi = N3.frac (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d46c3671f35a6bb8
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1628008809642 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 228415465428095039998439075796059756582954593719297579602252377335587880427767238515412929699617434951807847630129003446508938439341344853289805890650697163646613522703450112 rfl
  have hInt13 : (396952606373793643907395569944830656002766914380949849629711164165382910346625433827938752209187758194708197417822112826911947594940988241179506061456179945920932825141468687 : Int) * 1099511627776 < ((1628008809642 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39675225358598979155641160374120613983588389851629426656429185711485477497775607529526890861874115518849771799918166369145954871766668837777800518919197236353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS004G005082F04AtanPositive.lo) = N3.frac (1628008809642) 1099511627776 := root129_rdn_cert (1628008809642 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1628008809644 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229632342208383742916307642191157329425392164045662086252870727276059594641768810686361942983663951450370145020268613492133819784516872813069738468769886736898041201645584383 rfl
  have hInt17 : (396952606374038577713245095616770382458374509528151950767354214328506190339374323419959779645587547665237644977577993980908714747235766534120227811849136418661129560802599409 : Int) * 1099511627776 ≤ (1628008809644 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38458348578310276237772593979023041141150819525264920005810835771013763283774035358577877577827599020287474409778556323521073526591140877997867940800007663101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS004G005082F04AtanPositive.hi) = N3.frac (1628008809644) 1099511627776 := root129_rup_cert (1628008809644 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082F04AtanValue.lo = N3.frac (814004404821) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G005082F04AtanValue.hi = N3.frac (407002202411) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628008809642 : Int) * 549755813888 = (814004404821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082F04AtanPositive.lo) = q11EdgeS004G005082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628008809644 : Int) * 274877906944 = (407002202411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082F04AtanPositive.hi) = q11EdgeS004G005082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082F04 : EV := ⟨⟨((7688825802885 : Rat) / 1099511627776), ((3844412902187 : Rat) / 549755813888)⟩, ⟨((1048935111463 : Rat) / 549755813888), ((4195740446295 : Rat) / 2199023255552)⟩, ⟨((814004404821 : Rat) / 549755813888), ((407002202411 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G005082F04AtU_exact : edge q11EdgeS004G005082F04U q11EdgeS004G005082Y = q11EdgeS004G005082F04 := by
  refine q11Edge082_exact q11EdgeS004G005082F04U q11EdgeS004G005082Y q11EdgeS004G005082F04LogArgument q11EdgeS004G005082F04AtanArgument q11EdgeS004G005082F04LogValue q11EdgeS004G005082F04AtanValue q11EdgeS004G005082F04
    q11EdgeS004G005082F04LogArgument_exact q11EdgeS004G005082F04AtanArgument_exact q11EdgeS004G005082F04LogValue_exact q11EdgeS004G005082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F04U = N3.frac (1452773842704185610709) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (1452773842704185610709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452773842704185610709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082F04LogValue.lo = N3.frac (1048935111463) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G005082F04LogValue.hi = N3.frac (4195740446295) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1048935111463 : Int) * (549755813888 : Int) = (1048935111463 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) = N3.frac (1048935111463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4195740446295 : Int) * (2199023255552 : Int) = (4195740446295 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) = N3.frac (4195740446295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082F04AtanValue.lo = N3.frac (814004404821) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G005082F04AtanValue.hi = N3.frac (407002202411) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1048935111463 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (499179297575 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) - (1 : Rat)) = N3.frac (499179297575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4759480652295045208878979481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1452773842704185610709 : Int) * (499179297575 : Int) * (4759480652295045208878979481600 : Int) = (29007785053456356466645640709227 : Int) * 216436121822655205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) - (1 : Rat))) = N3.frac (29007785053456356466645640709227) (4759480652295045208878979481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (814004404821 : Int) * (185917212980275203471835136 : Int) = (166992488651335093638890625 : Int) * 43287224364531041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.lo) = N3.frac (166992488651335093638890625) (185917212980275203471835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4759480652295045208878979481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4759480652295045208878979481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((29007785053456356466645640709227 : Int) * 185917212980275203471835136 + (166992488651335093638890625 : Int) * 4759480652295045208878979481600) * (4759480652295045208878979481600 : Int) = (33282792762930534863801240709227 : Int) * 4759480652295045208878979481600 * 185917212980275203471835136 := rfl
  have hBridge57 : ((q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.lo)) = N3.frac (33282792762930534863801240709227) (4759480652295045208878979481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4195740446295 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1996717190743 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) - (1 : Rat)) = N3.frac (1996717190743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1452773842704185610709 : Int) * (1996717190743 : Int) * (475948065229504520887897948160000 : Int) = (2900778505989214458982518296466787 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) - (1 : Rat))) = N3.frac (2900778505989214458982518296466787) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (407002202411 : Int) * (92958606490137601735917568 : Int) = (83496244325770121503109375 : Int) * 43287224364531041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.hi) = N3.frac (83496244325770121503109375) (92958606490137601735917568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2900778505989214458982518296466787 : Int) * 92958606490137601735917568 + (83496244325770121503109375 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (3328279276937157481078438296466787 : Int) * 475948065229504520887897948160000 * 92958606490137601735917568 := rfl
  have hBridge77 : ((q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.hi)) = N3.frac (3328279276937157481078438296466787) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4759480652295045208878979481600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7688825802885 : Int) * 4759480652295045208878979481600 ≤ (33282792762930534863801240709227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2950364046128687718014388273152 rfl
  have hInt80 : (33282792762930534863801240709227 : Int) * 1099511627776 < ((7688825802885 : Int)+1) * 4759480652295045208878979481600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1809116606166357490864591208447 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.lo))) = N3.frac (7688825802885) 1099511627776 := root129_rdn_cert (7688825802885 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7688825804374 : Int)-1) * 475948065229504520887897948160000 < (3328279276937157481078438296466787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284147010877689861725188586995711 rfl
  have hInt84 : (3328279276937157481078438296466787 : Int) * 1099511627776 ≤ (7688825804374 : Int) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191801054351814659162709361164288 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.hi))) = N3.frac (7688825804374) 1099511627776 := root129_rup_cert (7688825804374 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082F04.g.lo = N3.frac (7688825802885) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7688825802885 : Int) * 1099511627776 = (7688825802885 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.lo))) = q11EdgeS004G005082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082F04.g.hi = N3.frac (3844412902187) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7688825804374 : Int) * 549755813888 = (3844412902187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F04AtanValue.hi))) = q11EdgeS004G005082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082F04.l.lo = N3.frac (1048935111463) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048935111463 : Int) * 549755813888 = (1048935111463 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.lo) = q11EdgeS004G005082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082F04.l.hi = N3.frac (4195740446295) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4195740446295 : Int) * 2199023255552 = (4195740446295 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F04LogValue.hi) = q11EdgeS004G005082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082F04.a.lo = N3.frac (814004404821) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814004404821 : Int) * 549755813888 = (814004404821 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G005082F04AtanValue.lo = q11EdgeS004G005082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082F04.a.hi = N3.frac (407002202411) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407002202411 : Int) * 274877906944 = (407002202411 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G005082F04AtanValue.hi = q11EdgeS004G005082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082F04_exact : edge (q11EdgeS004G005082X + frequencyEdge 4) q11EdgeS004G005082Y = q11EdgeS004G005082F04 := by
  rw [q11EdgeS004G005082F04U_exact]
  exact q11EdgeS004G005082F04AtU_exact

end Li2Lean.P0.Q11Data
end
