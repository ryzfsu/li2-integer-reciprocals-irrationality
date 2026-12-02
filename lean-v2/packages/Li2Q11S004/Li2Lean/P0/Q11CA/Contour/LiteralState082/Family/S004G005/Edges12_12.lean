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
def q11EdgeS004G005082F03U : Rat := ((1236337720881530405709 : Rat) / 216436121822655205000)
def q11EdgeS004G005082F03LogArgument : Rat := ((1545769493364574216695075943149474139792681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082F03AtanArgument : Rat := ((1236337720881530405709 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082F03U_exact : q11EdgeS004G005082X + frequencyEdge 3 = q11EdgeS004G005082F03U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 2 + (7 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (1236337720881530405709 : Int) * 216436121822655205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G005082X + frequencyEdge 3) = N3.frac (1236337720881530405709) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082F03U = N3.frac (1236337720881530405709) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1236337720881530405709 : Int) * 216436121822655205000 = (1236337720881530405709 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X + frequencyEdge 3) = q11EdgeS004G005082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082F03LogArgument_exact : q11EdgeS004G005082F03U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082F03LogArgument := by
  have hBridge1 : q11EdgeS004G005082F03U = N3.frac (1236337720881530405709) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1236337720881530405709 : Int) * (1236337720881530405709 : Int) * (46844594829631244658081196313592025000000 : Int) = (1528530960074536984586975943149474139792681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082F03U * q11EdgeS004G005082F03U) = N3.frac (1528530960074536984586975943149474139792681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03U ^ 2) = (q11EdgeS004G005082F03U * q11EdgeS004G005082F03U) := pow_two q11EdgeS004G005082F03U
  have hBridge8 : (q11EdgeS004G005082F03U ^ 2) = N3.frac (1528530960074536984586975943149474139792681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1528530960074536984586975943149474139792681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (1545769493364574216695075943149474139792681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082F03U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (1545769493364574216695075943149474139792681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082F03LogArgument = N3.frac (1545769493364574216695075943149474139792681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1545769493364574216695075943149474139792681 : Int) * 46844594829631244658081196313592025000000 = (1545769493364574216695075943149474139792681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082F03U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082F03AtanArgument_exact : q11EdgeS004G005082F03U / q11EdgeS004G005082Y = q11EdgeS004G005082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G005082F03U = N3.frac (1236337720881530405709) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1236337720881530405709 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (1236337720881530405709 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082F03U / q11EdgeS004G005082Y) = N3.frac (1236337720881530405709) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082F03AtanArgument = N3.frac (1236337720881530405709) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236337720881530405709 : Int) * 131295595090000000000 = (1236337720881530405709 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082F03U / q11EdgeS004G005082Y) = q11EdgeS004G005082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082F03LogK : Int := 5
def q11EdgeS004G005082F03LogDown : Rat := ((1133796451061 : Rat) / 1099511627776)
def q11EdgeS004G005082F03LogUp : Rat := ((566898225531 : Rat) / 549755813888)
def q11EdgeS004G005082F03LogY : Rat := ((34284823285 : Rat) / 2233308078837)
theorem q11EdgeS004G005082F03LogK_exact : logRed q11EdgeS004G005082F03LogArgument = q11EdgeS004G005082F03LogK := by
  have hBridge1 : q11EdgeS004G005082F03LogArgument = N3.frac (1545769493364574216695075943149474139792681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22213934258543414825188004995278641917721 : Int) * 1545769493364574216695075943149474139792681 + (-733011397138663538809524848020006742197408 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082F03LogArgument.num = (1545769493364574216695075943149474139792681 : Int) ∧ q11EdgeS004G005082F03LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (22213934258543414825188004995278641917721) (-733011397138663538809524848020006742197408) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1545769493364574216695075943149474139792681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1545769493364574216695075943149474139792681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1545769493364574216695075943149474139792681 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1545769493364574216695075943149474139792681 : Int) * 1 * (1499027034548199829058598282034944800000000 : Int) = (1545769493364574216695075943149474139792681 : Int) * 46844594829631244658081196313592025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082F03LogArgument / pow2z (5 : Int)) = N3.frac (1545769493364574216695075943149474139792681) (1499027034548199829058598282034944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1499027034548199829058598282034944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1499027034548199829058598282034944799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1545769493364574216695075943149474139792681 : Int) * 3 ≤ (4 : Int) * 1499027034548199829058598282034944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1358799658099076666149165298691356780621957 rfl
  have hBridge42 : (q11EdgeS004G005082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1499027034548199829058598282034944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1499027034548199829058598282034944799999999 rfl
  have hInt45 : (2 : Int) * 1499027034548199829058598282034944800000000 ≤ (1545769493364574216695075943149474139792681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1639254410997322991968031265378532819378043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G005082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1545769493364574216695075943149474139792681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G005082F03LogDown_exact : rdn (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK) = q11EdgeS004G005082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogArgument = N3.frac (1545769493364574216695075943149474139792681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1499027034548199829058598282034944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1545769493364574216695075943149474139792681 : Int) * 1 * (1499027034548199829058598282034944800000000 : Int) = (1545769493364574216695075943149474139792681 : Int) * 46844594829631244658081196313592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK) = N3.frac (1545769493364574216695075943149474139792681) (1499027034548199829058598282034944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1499027034548199829058598282034944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133796451061 : Int) * 1499027034548199829058598282034944800000000 ≤ (1545769493364574216695075943149474139792681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521824278677512517724780096831628681107456 rfl
  have hInt18 : (1545769493364574216695075943149474139792681 : Int) * 1099511627776 < ((1133796451061 : Int)+1) * 1499027034548199829058598282034944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977202755870687311333818185203316118892543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK)) = N3.frac (1133796451061) 1099511627776 := root129_rdn_cert (1133796451061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F03LogDown = N3.frac (1133796451061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133796451061 : Int) * 1099511627776 = (1133796451061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK)) = q11EdgeS004G005082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F03LogUp_exact : rup (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK) = q11EdgeS004G005082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogArgument = N3.frac (1545769493364574216695075943149474139792681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1499027034548199829058598282034944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1545769493364574216695075943149474139792681 : Int) * 1 * (1499027034548199829058598282034944800000000 : Int) = (1545769493364574216695075943149474139792681 : Int) * 46844594829631244658081196313592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK) = N3.frac (1545769493364574216695075943149474139792681) (1499027034548199829058598282034944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1499027034548199829058598282034944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133796451062 : Int)-1) * 1499027034548199829058598282034944800000000 < (1545769493364574216695075943149474139792681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521824278677512517724780096831628681107455 rfl
  have hInt18 : (1545769493364574216695075943149474139792681 : Int) * 1099511627776 ≤ (1133796451062 : Int) * 1499027034548199829058598282034944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977202755870687311333818185203316118892544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK)) = N3.frac (1133796451062) 1099511627776 := root129_rup_cert (1133796451062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F03LogUp = N3.frac (566898225531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133796451062 : Int) * 549755813888 = (566898225531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082F03LogArgument / pow2z q11EdgeS004G005082F03LogK)) = q11EdgeS004G005082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F03LogY_exact : logCoordinate q11EdgeS004G005082F03LogDown = q11EdgeS004G005082F03LogY := by
  have hBridge1 : q11EdgeS004G005082F03LogDown = N3.frac (1133796451061) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133796451061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34284823285 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082F03LogDown - (1 : Rat)) = N3.frac (34284823285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133796451061 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233308078837 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082F03LogDown + (1 : Rat)) = N3.frac (2233308078837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34284823285 : Int) * 1099511627776 * (2233308078837 : Int) = (34284823285 : Int) * 1099511627776 * (2233308078837 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082F03LogDown - (1 : Rat)) / (q11EdgeS004G005082F03LogDown + (1 : Rat))) = N3.frac (34284823285) (2233308078837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082F03LogDown = ((q11EdgeS004G005082F03LogDown - (1 : Rat)) / (q11EdgeS004G005082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082F03LogDown = N3.frac (34284823285) (2233308078837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt23 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34284823285 : Int) * 2233308078837 = (34284823285 : Int) * 2233308078837 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082F03LogDown = q11EdgeS004G005082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082F03LogH0 : Rat := ((237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148 : Rat) / 237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373)
def q11EdgeS004G005082F03LogH1 : Rat := ((15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599 : Rat) / 47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317)
def q11EdgeS004G005082F03LogH2 : Rat := ((9555549395291780332711236000334772972745057731141451203725358513113163977568 : Rat) / 47769704113174717201815629060358998113538369834979796127155824885015245463465)
def q11EdgeS004G005082F03LogH3 : Rat := ((273694989654927845504255843781447633666556136744071 : Rat) / 1915513746517748526727245921038986083908536809201597)
def q11EdgeS004G005082F03LogH4 : Rat := ((6097210418550431442635476 : Rat) / 54864314724984729879998259)
def q11EdgeS004G005082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F03LogP1 : Rat := ((1175449107683678191225 : Rat) / 4987664974998611807272569)
def q11EdgeS004G005082F03LogP2 : Rat := ((1381680604754355288169018841306687667000625 : Rat) / 24876801902827902944509687286220598492318659859761)
def q11EdgeS004G005082F03LogP3 : Rat := ((1624095233962351774548122620936529174811299564362877420944515625 : Rat) / 124077153540713551173547088468464930165034726844103366564041103597442196009)
def q11EdgeS004G005082F03LogP4 : Rat := ((1909041293554360956944979914276572187412781548204264405254936492641536248583750390625 : Rat) / 618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121)
def q11EdgeS004G005082F03LogP5 : Rat := ((2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625 : Rat) / 3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849)
def q11EdgeS004G005082F03LogP6 : Rat := ((2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625 : Rat) / 15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081)
theorem q11EdgeS004G005082F03LogH6_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 6 0 = q11EdgeS004G005082F03LogH6 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082F03LogH5_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 5 1 = q11EdgeS004G005082F03LogH5 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1175449107683678191225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4987664974998611807272569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH6)) = q11EdgeS004G005082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 5 0 q11EdgeS004G005082F03LogH6 q11EdgeS004G005082F03LogH5 q11EdgeS004G005082F03LogH6_exact hBridge32
theorem q11EdgeS004G005082F03LogH4_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 4 2 = q11EdgeS004G005082F03LogH4 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH4 = N3.frac (6097210418550431442635476) (54864314724984729879998259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54864314724984729879998259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1175449107683678191225 : Int) * (1 : Int) * (54864314724984729879998259 : Int) = (1175449107683678191225 : Int) * 4987664974998611807272569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH5) = N3.frac (1175449107683678191225) (54864314724984729879998259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54864314724984729879998259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54864314724984729879998259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54864314724984729879998259 + (1175449107683678191225 : Int) * 9) * (54864314724984729879998259 : Int) = (6097210418550431442635476 : Int) * 9 * 54864314724984729879998259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH5)) = N3.frac (6097210418550431442635476) (54864314724984729879998259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54864314724984729879998259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54864314724984729879998259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6097210418550431442635476 : Int) * 54864314724984729879998259 = (6097210418550431442635476 : Int) * 54864314724984729879998259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH5)) = q11EdgeS004G005082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 4 1 q11EdgeS004G005082F03LogH5 q11EdgeS004G005082F03LogH4 q11EdgeS004G005082F03LogH5_exact hBridge32
theorem q11EdgeS004G005082F03LogH3_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 3 3 = q11EdgeS004G005082F03LogH3 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH3 = N3.frac (273694989654927845504255843781447633666556136744071) (1915513746517748526727245921038986083908536809201597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F03LogH4 = N3.frac (6097210418550431442635476) (54864314724984729879998259) := rfl
  have hInt19 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54864314724984729879998259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273644820931106932389606560148426583415505258457371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1175449107683678191225 : Int) * (6097210418550431442635476 : Int) * (273644820931106932389606560148426583415505258457371 : Int) = (7166960545844730664183376145864321578696898100 : Int) * 4987664974998611807272569 * 54864314724984729879998259 := rfl
  have hBridge23 : ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH4) = N3.frac (7166960545844730664183376145864321578696898100) (273644820931106932389606560148426583415505258457371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273644820931106932389606560148426583415505258457371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1915513746517748526727245921038986083908536809201597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273644820931106932389606560148426583415505258457371 + (7166960545844730664183376145864321578696898100 : Int) * 7) * (1915513746517748526727245921038986083908536809201597 : Int) = (273694989654927845504255843781447633666556136744071 : Int) * 7 * 273644820931106932389606560148426583415505258457371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH4)) = N3.frac (273694989654927845504255843781447633666556136744071) (1915513746517748526727245921038986083908536809201597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1915513746517748526727245921038986083908536809201597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1915513746517748526727245921038986083908536809201597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273694989654927845504255843781447633666556136744071 : Int) * 1915513746517748526727245921038986083908536809201597 = (273694989654927845504255843781447633666556136744071 : Int) * 1915513746517748526727245921038986083908536809201597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH4)) = q11EdgeS004G005082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 3 2 q11EdgeS004G005082F03LogH4 q11EdgeS004G005082F03LogH3 q11EdgeS004G005082F03LogH4_exact hBridge32
theorem q11EdgeS004G005082F03LogH2_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 2 4 = q11EdgeS004G005082F03LogH2 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH2 = N3.frac (9555549395291780332711236000334772972745057731141451203725358513113163977568) (47769704113174717201815629060358998113538369834979796127155824885015245463465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F03LogH3 = N3.frac (273694989654927845504255843781447633666556136744071) (1915513746517748526727245921038986083908536809201597) := rfl
  have hInt19 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1915513746517748526727245921038986083908536809201597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9553940822634943440363125812071799622707673966995959225431164977003049092693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1175449107683678191225 : Int) * (273694989654927845504255843781447633666556136744071 : Int) * (9553940822634943440363125812071799622707673966995959225431164977003049092693 : Int) = (321714531367378469622037652594670007476752829098395658838707222022976975 : Int) * 4987664974998611807272569 * 1915513746517748526727245921038986083908536809201597 := rfl
  have hBridge23 : ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH3) = N3.frac (321714531367378469622037652594670007476752829098395658838707222022976975) (9553940822634943440363125812071799622707673966995959225431164977003049092693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9553940822634943440363125812071799622707673966995959225431164977003049092693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47769704113174717201815629060358998113538369834979796127155824885015245463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9553940822634943440363125812071799622707673966995959225431164977003049092693 + (321714531367378469622037652594670007476752829098395658838707222022976975 : Int) * 5) * (47769704113174717201815629060358998113538369834979796127155824885015245463465 : Int) = (9555549395291780332711236000334772972745057731141451203725358513113163977568 : Int) * 5 * 9553940822634943440363125812071799622707673966995959225431164977003049092693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH3)) = N3.frac (9555549395291780332711236000334772972745057731141451203725358513113163977568) (47769704113174717201815629060358998113538369834979796127155824885015245463465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47769704113174717201815629060358998113538369834979796127155824885015245463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47769704113174717201815629060358998113538369834979796127155824885015245463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9555549395291780332711236000334772972745057731141451203725358513113163977568 : Int) * 47769704113174717201815629060358998113538369834979796127155824885015245463465 = (9555549395291780332711236000334772972745057731141451203725358513113163977568 : Int) * 47769704113174717201815629060358998113538369834979796127155824885015245463465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH3)) = q11EdgeS004G005082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 2 3 q11EdgeS004G005082F03LogH3 q11EdgeS004G005082F03LogH2 q11EdgeS004G005082F03LogH3_exact hBridge32
theorem q11EdgeS004G005082F03LogH1_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 1 5 = q11EdgeS004G005082F03LogH1 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH1 = N3.frac (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599) (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F03LogH2 = N3.frac (9555549395291780332711236000334772972745057731141451203725358513113163977568) (47769704113174717201815629060358998113538369834979796127155824885015245463465) := rfl
  have hInt19 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47769704113174717201815629060358998113538369834979796127155824885015245463465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1175449107683678191225 : Int) * (9555549395291780332711236000334772972745057731141451203725358513113163977568 : Int) * (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) = (2246412402024606784651962430887561424160778905842204440157607490215653695457347404739303342888160 : Int) * 4987664974998611807272569 * 47769704113174717201815629060358998113538369834979796127155824885015245463465 := rfl
  have hBridge23 : ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH2) = N3.frac (2246412402024606784651962430887561424160778905842204440157607490215653695457347404739303342888160) (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 + (2246412402024606784651962430887561424160778905842204440157607490215653695457347404739303342888160 : Int) * 3) * (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) = (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599 : Int) * 3 * 47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH2)) = N3.frac (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599) (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599 : Int) * 47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 = (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599 : Int) * 47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH2)) = q11EdgeS004G005082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 1 4 q11EdgeS004G005082F03LogH2 q11EdgeS004G005082F03LogH1 q11EdgeS004G005082F03LogH2_exact hBridge32
theorem q11EdgeS004G005082F03LogH0_exact : hsum (q11EdgeS004G005082F03LogY ^ 2) 0 6 = q11EdgeS004G005082F03LogH0 := by
  have hBridge1 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt2 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge6 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge8 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F03LogH0 = N3.frac (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148) (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F03LogH1 = N3.frac (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599) (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317) := rfl
  have hInt19 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1175449107683678191225 : Int) * (15886198417157268572596943935909028579185220632453177108615388538533509344610134327592276408141967599 : Int) * (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) = (18673417753933372221501781804467949107705763365179245577882939124199992848923323541293078603940212487466224364096876118775 : Int) * 4987664974998611807272569 * 47651856014265731897436875920434423053283179560642004712525692793129881072744030940562611314397238317 := rfl
  have hBridge23 : ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH1) = N3.frac (18673417753933372221501781804467949107705763365179245577882939124199992848923323541293078603940212487466224364096876118775) (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 + (18673417753933372221501781804467949107705763365179245577882939124199992848923323541293078603940212487466224364096876118775 : Int) * 1) * (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) = (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148 : Int) * 1 * 237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH1)) = N3.frac (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148) (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148 : Int) * 237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 = (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148 : Int) * 237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F03LogY ^ 2) * q11EdgeS004G005082F03LogH1)) = q11EdgeS004G005082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 0 5 q11EdgeS004G005082F03LogH1 q11EdgeS004G005082F03LogH0 q11EdgeS004G005082F03LogH1_exact hBridge32
theorem q11EdgeS004G005082F03LogP0_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F03LogP0 := by
  have hBridge1 : q11EdgeS004G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082F03LogP1_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F03LogP1 := by
  have hBridge1 : q11EdgeS004G005082F03LogP1 = N3.frac (1175449107683678191225) (4987664974998611807272569) := rfl
  have hBridge2 : q11EdgeS004G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt4 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge8 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge10 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1175449107683678191225 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 1 * 4987664974998611807272569 := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogP0 * (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1175449107683678191225 : Int) * 4987664974998611807272569 = (1175449107683678191225 : Int) * 4987664974998611807272569 := rfl
  have hBridge19 : (q11EdgeS004G005082F03LogP0 * (q11EdgeS004G005082F03LogY ^ 2)) = q11EdgeS004G005082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 0 q11EdgeS004G005082F03LogP0 q11EdgeS004G005082F03LogP1 q11EdgeS004G005082F03LogP0_exact hBridge19
theorem q11EdgeS004G005082F03LogP2_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F03LogP2 := by
  have hBridge1 : q11EdgeS004G005082F03LogP2 = N3.frac (1381680604754355288169018841306687667000625) (24876801902827902944509687286220598492318659859761) := rfl
  have hBridge2 : q11EdgeS004G005082F03LogP1 = N3.frac (1175449107683678191225) (4987664974998611807272569) := rfl
  have hBridge3 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt4 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge8 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge10 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge9.trans hBridge8
  have hInt11 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24876801902827902944509687286220598492318659859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1175449107683678191225 : Int) * (1175449107683678191225 : Int) * (24876801902827902944509687286220598492318659859761 : Int) = (1381680604754355288169018841306687667000625 : Int) * 4987664974998611807272569 * 4987664974998611807272569 := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogP1 * (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (1381680604754355288169018841306687667000625) (24876801902827902944509687286220598492318659859761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24876801902827902944509687286220598492318659859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24876801902827902944509687286220598492318659859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1381680604754355288169018841306687667000625 : Int) * 24876801902827902944509687286220598492318659859761 = (1381680604754355288169018841306687667000625 : Int) * 24876801902827902944509687286220598492318659859761 := rfl
  have hBridge19 : (q11EdgeS004G005082F03LogP1 * (q11EdgeS004G005082F03LogY ^ 2)) = q11EdgeS004G005082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 1 q11EdgeS004G005082F03LogP1 q11EdgeS004G005082F03LogP2 q11EdgeS004G005082F03LogP1_exact hBridge19
theorem q11EdgeS004G005082F03LogP3_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F03LogP3 := by
  have hBridge1 : q11EdgeS004G005082F03LogP3 = N3.frac (1624095233962351774548122620936529174811299564362877420944515625) (124077153540713551173547088468464930165034726844103366564041103597442196009) := rfl
  have hBridge2 : q11EdgeS004G005082F03LogP2 = N3.frac (1381680604754355288169018841306687667000625) (24876801902827902944509687286220598492318659859761) := rfl
  have hBridge3 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt4 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge8 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge10 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge9.trans hBridge8
  have hInt11 : (24876801902827902944509687286220598492318659859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124077153540713551173547088468464930165034726844103366564041103597442196009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1381680604754355288169018841306687667000625 : Int) * (1175449107683678191225 : Int) * (124077153540713551173547088468464930165034726844103366564041103597442196009 : Int) = (1624095233962351774548122620936529174811299564362877420944515625 : Int) * 24876801902827902944509687286220598492318659859761 * 4987664974998611807272569 := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogP2 * (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (1624095233962351774548122620936529174811299564362877420944515625) (124077153540713551173547088468464930165034726844103366564041103597442196009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124077153540713551173547088468464930165034726844103366564041103597442196009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124077153540713551173547088468464930165034726844103366564041103597442196009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1624095233962351774548122620936529174811299564362877420944515625 : Int) * 124077153540713551173547088468464930165034726844103366564041103597442196009 = (1624095233962351774548122620936529174811299564362877420944515625 : Int) * 124077153540713551173547088468464930165034726844103366564041103597442196009 := rfl
  have hBridge19 : (q11EdgeS004G005082F03LogP2 * (q11EdgeS004G005082F03LogY ^ 2)) = q11EdgeS004G005082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 2 q11EdgeS004G005082F03LogP2 q11EdgeS004G005082F03LogP3 q11EdgeS004G005082F03LogP2_exact hBridge19
theorem q11EdgeS004G005082F03LogP4_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F03LogP4 := by
  have hBridge1 : q11EdgeS004G005082F03LogP4 = N3.frac (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625) (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121) := rfl
  have hBridge2 : q11EdgeS004G005082F03LogP3 = N3.frac (1624095233962351774548122620936529174811299564362877420944515625) (124077153540713551173547088468464930165034726844103366564041103597442196009) := rfl
  have hBridge3 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt4 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge8 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge10 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge9.trans hBridge8
  have hInt11 : (124077153540713551173547088468464930165034726844103366564041103597442196009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1624095233962351774548122620936529174811299564362877420944515625 : Int) * (1175449107683678191225 : Int) * (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 : Int) = (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625 : Int) * 124077153540713551173547088468464930165034726844103366564041103597442196009 * 4987664974998611807272569 := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogP3 * (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625) (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625 : Int) * 618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 = (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625 : Int) * 618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 := rfl
  have hBridge19 : (q11EdgeS004G005082F03LogP3 * (q11EdgeS004G005082F03LogY ^ 2)) = q11EdgeS004G005082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 3 q11EdgeS004G005082F03LogP3 q11EdgeS004G005082F03LogP4 q11EdgeS004G005082F03LogP3_exact hBridge19
theorem q11EdgeS004G005082F03LogP5_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F03LogP5 := by
  have hBridge1 : q11EdgeS004G005082F03LogP5 = N3.frac (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625) (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849) := rfl
  have hBridge2 : q11EdgeS004G005082F03LogP4 = N3.frac (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625) (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121) := rfl
  have hBridge3 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt4 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge8 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge10 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge9.trans hBridge8
  have hInt11 : (618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909041293554360956944979914276572187412781548204264405254936492641536248583750390625 : Int) * (1175449107683678191225 : Int) * (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 : Int) = (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625 : Int) * 618855272912541972693985401564083416276404929358987074188645360949738715230441960267046900186977121 * 4987664974998611807272569 := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogP4 * (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625) (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625 : Int) * 3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 = (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625 : Int) * 3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 := rfl
  have hBridge19 : (q11EdgeS004G005082F03LogP4 * (q11EdgeS004G005082F03LogY ^ 2)) = q11EdgeS004G005082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 4 q11EdgeS004G005082F03LogP4 q11EdgeS004G005082F03LogP5 q11EdgeS004G005082F03LogP4_exact hBridge19
theorem q11EdgeS004G005082F03LogP6_exact : (q11EdgeS004G005082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F03LogP6 := by
  have hBridge1 : q11EdgeS004G005082F03LogP6 = N3.frac (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625) (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081) := rfl
  have hBridge2 : q11EdgeS004G005082F03LogP5 = N3.frac (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625) (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849) := rfl
  have hBridge3 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hInt4 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge8 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge10 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge9.trans hBridge8
  have hInt11 : (3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2243980885039768341347721838624237298351953138706292250071147843033551220797310436108067856864387197265625 : Int) * (1175449107683678191225 : Int) * (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 : Int) = (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625 : Int) * 3086642769299092745034007863046287744618843242350198692711374784352215115011346395746688909700404079568554421206531813893849 * 4987664974998611807272569 := rfl
  have hBridge15 : (q11EdgeS004G005082F03LogP5 * (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625) (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625 : Int) * 15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 = (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625 : Int) * 15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 := rfl
  have hBridge19 : (q11EdgeS004G005082F03LogP5 * (q11EdgeS004G005082F03LogY ^ 2)) = q11EdgeS004G005082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03LogY ^ 2) 5 q11EdgeS004G005082F03LogP5 q11EdgeS004G005082F03LogP6 q11EdgeS004G005082F03LogP5_exact hBridge19
def q11EdgeS004G005082F03LogPositive : QI := ⟨((1922189036555 : Rat) / 549755813888), ((480547259139 : Rat) / 137438953472)⟩
theorem q11EdgeS004G005082F03LogPositive_exact : logPos q11EdgeS004G005082F03LogArgument q11EdgeS004G005082F03LogK = q11EdgeS004G005082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082F03LogArgument q11EdgeS004G005082F03LogK q11EdgeS004G005082F03LogDown q11EdgeS004G005082F03LogUp q11EdgeS004G005082F03LogY q11EdgeS004G005082F03LogH0 q11EdgeS004G005082F03LogP6 q11EdgeS004G005082F03LogPositive
    q11EdgeS004G005082F03LogDown_exact q11EdgeS004G005082F03LogUp_exact q11EdgeS004G005082F03LogY_exact q11EdgeS004G005082F03LogH0_exact q11EdgeS004G005082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03LogDown = N3.frac (1133796451061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F03LogUp = N3.frac (566898225531) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082F03LogY = N3.frac (34284823285) (2233308078837) := rfl
  have hBridge7 : q11EdgeS004G005082F03LogH0 = N3.frac (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148) (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373) := rfl
  have hBridge8 : q11EdgeS004G005082F03LogP6 = N3.frac (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625) (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133796451061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133796451060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233308078837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233308078836 rfl
  have hInt15 : (0 : Int) * 2233308078837 ≤ (34284823285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34284823285 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G005082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34284823285 : Int) * (237690166653784074739840107236368624284758635424330478584353741334244763848722595796036339125535054339266156657267046545945148 : Int) * (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) = (8149165360307186779002650425754348008721509334400911447704044987573181847490010669853589790357300769094612617575527001881599032483171180 : Int) * 2233308078837 * 237671493236030141367618605454564156335650929660965299338775858395120563855873672472495046046931114126778690432902949669826373 := rfl
  have hBridge21 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0) = N3.frac (8149165360307186779002650425754348008721509334400911447704044987573181847490010669853589790357300769094612617575527001881599032483171180) (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8149165360307186779002650425754348008721509334400911447704044987573181847490010669853589790357300769094612617575527001881599032483171180 : Int) * (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) = (16298330720614373558005300851508696017443018668801822895408089975146363694980021339707179580714601538189225235151054003763198064966342360 : Int) * 1 * 530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) = N3.frac (16298330720614373558005300851508696017443018668801822895408089975146363694980021339707179580714601538189225235151054003763198064966342360) (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34382090605536173772374133100410914740342828323683653127790424566429276261018484122521483018220846230082077481828259571554262675773571329518842747873999455321797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34284823285 : Int) * (2637685328979226148951514293500886686308945787180602355943830840613641688409696895748104719149827512138718187191484765869140625 : Int) * (34382090605536173772374133100410914740342828323683653127790424566429276261018484122521483018220846230082077481828259571554262675773571329518842747873999455321797 : Int) = (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * 2233308078837 * 15395140030765805328638207719920643603550897838785120642333197430362041618785321604697195222830020063435847514420916898677852376254293426056375528081 := rfl
  have hBridge31 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) = N3.frac (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125) (34382090605536173772374133100410914740342828323683653127790424566429276261018484122521483018220846230082077481828259571554262675773571329518842747873999455321797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233308078837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34284823285 : Int) * (34284823285 : Int) * (4987664974998611807272569 : Int) = (1175449107683678191225 : Int) * 2233308078837 * 2233308078837 := rfl
  have hBridge36 : (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) = N3.frac (1175449107683678191225) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G005082F03LogY ^ 2) = (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogY) := pow_two q11EdgeS004G005082F03LogY
  have hBridge38 : (q11EdgeS004G005082F03LogY ^ 2) = N3.frac (1175449107683678191225) (4987664974998611807272569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4987664974998611807272569 - (1175449107683678191225 : Int) * 1) * (4987664974998611807272569 : Int) = (4986489525890928129081344 : Int) * 1 * 4987664974998611807272569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2)) = N3.frac (4986489525890928129081344) (4987664974998611807272569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34382090605536173772374133100410914740342828323683653127790424566429276261018484122521483018220846230082077481828259571554262675773571329518842747873999455321797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4987664974998611807272569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34373987736172421424798505666304474858100146460928156917777963908295330284115808898978840513758831863179569522441468980107965775492360085727440839210459172175872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4986489525890928129081344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * 4987664974998611807272569 * (34373987736172421424798505666304474858100146460928156917777963908295330284115808898978840513758831863179569522441468980107965775492360085727440839210459172175872 : Int) = (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * 34382090605536173772374133100410914740342828323683653127790424566429276261018484122521483018220846230082077481828259571554262675773571329518842747873999455321797 * (4986489525890928129081344 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))) = N3.frac (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125) (34373987736172421424798505666304474858100146460928156917777963908295330284115808898978840513758831863179569522441468980107965775492360085727440839210459172175872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34373987736172421424798505666304474858100146460928156917777963908295330284115808898978840513758831863179569522441468980107965775492360085727440839210459172175872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * (17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 : Int) = (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * 1 * 34373987736172421424798505666304474858100146460928156917777963908295330284115808898978840513758831863179569522441468980107965775492360085727440839210459172175872 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2)))) = N3.frac (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125) (17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G005082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G005082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G005082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G005082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((566898225531 : Int) * 1099511627776 - (1133796451061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G005082F03LogUp - q11EdgeS004G005082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133796451061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133796451061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133796451061 : Int) = (1 : Int) * 1099511627776 * (1133796451061 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G005082F03LogUp - q11EdgeS004G005082F03LogDown) / q11EdgeS004G005082F03LogDown) = N3.frac (1) (1133796451061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (441132842614212741618247489384240760678951879581911347111483870156456738646152880870228453259905008910804475537998851911385560785485287766835490769867559376257024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16298330720614373558005300851508696017443018668801822895408089975146363694980021339707179580714601538189225235151054003763198064966342360 : Int) * 17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 - (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * 530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201) * (441132842614212741618247489384240760678951879581911347111483870156456738646152880870228453259905008910804475537998851911385560785485287766835490769867559376257024 : Int) = (13545242571308319434580407158765119826947203826752483296284569092481671387879905263580703202789165547787331546180225292064853657422301593398661515826228986191765 : Int) * 530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 * 17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) = N3.frac (13545242571308319434580407158765119826947203826752483296284569092481671387879905263580703202789165547787331546180225292064853657422301593398661515826228986191765) (441132842614212741618247489384240760678951879581911347111483870156456738646152880870228453259905008910804475537998851911385560785485287766835490769867559376257024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G005082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (441132842614212741618247489384240760678951879581911347111483870156456738646152880870228453259905008910804475537998851911385560785485287766835490769867559376257024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (42069706212445520555329083383964611118216693838301787100933444038053201546302116477034421277990818873482177308845410529268795088337448860820340229975467622400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13545242571308319434580407158765119826947203826752483296284569092481671387879905263580703202789165547787331546180225292064853657422301593398661515826228986191765 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 441132842614212741618247489384240760678951879581911347111483870156456738646152880870228453259905008910804475537998851911385560785485287766835490769867559376257024) * (42069706212445520555329083383964611118216693838301787100933444038053201546302116477034421277990818873482177308845410529268795088337448860820340229975467622400000000000000000000 : Int) = (147094266235684070449490109447390035346795052049279729428925599044577410855729908465569360508436588567758222863372557789583519342982159693224368703516462985250475986404981053829 : Int) * 441132842614212741618247489384240760678951879581911347111483870156456738646152880870228453259905008910804475537998851911385560785485287766835490769867559376257024 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogK : Rat) * L2.lo)) = N3.frac (147094266235684070449490109447390035346795052049279729428925599044577410855729908465569360508436588567758222863372557789583519342982159693224368703516462985250475986404981053829) (42069706212445520555329083383964611118216693838301787100933444038053201546302116477034421277990818873482177308845410529268795088337448860820340229975467622400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16298330720614373558005300851508696017443018668801822895408089975146363694980021339707179580714601538189225235151054003763198064966342360 : Int) * 17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 + (90432575385489857952853755585829524030911435228132170153388909756371706247435490751136838169726391691907145454275605654593085762939453125 : Int) * 530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201) * (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 : Int) = (40635727713924958303755148092904724918966350958617667635554467638470146517843337682844590851129601708937669711618813740515114672666863223466791882686179634356545 : Int) * 530793665953279515206341827509469765079134299452983432417204138731762264519953412427715683011071577830156107986177238379990440551985768201 * 17186993868086210712399252833152237429050073230464078458888981954147665142057904449489420256879415931589784761220734490053982887746180042863720419605229586087936 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) = N3.frac (40635727713924958303755148092904724918966350958617667635554467638470146517843337682844590851129601708937669711618813740515114672666863223466791882686179634356545) (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133796451061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((40635727713924958303755148092904724918966350958617667635554467638470146517843337682844590851129601708937669711618813740515114672666863223466791882686179634356545 : Int) * 1133796451061 + (1 : Int) * 1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072) * (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 : Int) = (40635727715092185919086109593964807013532774393531298185643394118783346135691025794235362586589768786067323590758980973219255810024510564504058346573914292658497 : Int) * 1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 * 1133796451061 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogUp - q11EdgeS004G005082F03LogDown) / q11EdgeS004G005082F03LogDown)) = N3.frac (40635727715092185919086109593964807013532774393531298185643394118783346135691025794235362586589768786067323590758980973219255810024510564504058346573914292658497) (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G005082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (126209118637336561665987250151893833354650081514905361302800332114159604638906349431103263833972456620446531926536231587806385265012346582461020689926402867200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((40635727715092185919086109593964807013532774393531298185643394118783346135691025794235362586589768786067323590758980973219255810024510564504058346573914292658497 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072) * (126209118637336561665987250151893833354650081514905361302800332114159604638906349431103263833972456620446531926536231587806385265012346582461020689926402867200000000000000000000 : Int) = (441282798707163526848916827285201668717479126947670336406414664587790593828435793212092002581858319680836500612891118520145093281596510032410805353224932421421606788555688457073 : Int) * 1323398527842638224854742468152722282036855638745734041334451610469370215938458642610685359779715026732413426613996555734156682356455863300506472309602678128771072 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogUp - q11EdgeS004G005082F03LogDown) / q11EdgeS004G005082F03LogDown)) + ((q11EdgeS004G005082F03LogK : Rat) * L2.hi)) = N3.frac (441282798707163526848916827285201668717479126947670336406414664587790593828435793212092002581858319680836500612891118520145093281596510032410805353224932421421606788555688457073) (126209118637336561665987250151893833354650081514905361302800332114159604638906349431103263833972456620446531926536231587806385265012346582461020689926402867200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (42069706212445520555329083383964611118216693838301787100933444038053201546302116477034421277990818873482177308845410529268795088337448860820340229975467622400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3844378073110 : Int) * 42069706212445520555329083383964611118216693838301787100933444038053201546302116477034421277990818873482177308845410529268795088337448860820340229975467622400000000000000000000 ≤ (147094266235684070449490109447390035346795052049279729428925599044577410855729908465569360508436588567758222863372557789583519342982159693224368703516462985250475986404981053829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8201743445411506123823635836428465840765663002869630932234919783721765689279983436156563903802413209255974976328130950942561411438283985674471353498057226939964849963667554304 rfl
  have hInt114 : (147094266235684070449490109447390035346795052049279729428925599044577410855729908465569360508436588567758222863372557789583519342982159693224368703516462985250475986404981053829 : Int) * 1099511627776 < ((3844378073110 : Int)+1) * 42069706212445520555329083383964611118216693838301787100933444038053201546302116477034421277990818873482177308845410529268795088337448860820340229975467622400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33867962767034014431505447547536145277451030835432156168698524254331435857022133040877857374188405664226202332517279578326233676899164875145868876477410395460035150036332445695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogK : Rat) * L2.lo))) = N3.frac (3844378073110) 1099511627776 := root129_rdn_cert (3844378073110 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (126209118637336561665987250151893833354650081514905361302800332114159604638906349431103263833972456620446531926536231587806385265012346582461020689926402867200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3844378073112 : Int)-1) * 126209118637336561665987250151893833354650081514905361302800332114159604638906349431103263833972456620446531926536231587806385265012346582461020689926402867200000000000000000000 < (441282798707163526848916827285201668717479126947670336406414664587790593828435793212092002581858319680836500612891118520145093281596510032410805353224932421421606788555688457073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20788798791528064358380628593951667605405242463696767554946114892730102200992896140548756125444090055634773479708373297272249470714323249871634735026468203076863460668130459647 rfl
  have hInt118 : (441282798707163526848916827285201668717479126947670336406414664587790593828435793212092002581858319680836500612891118520145093281596510032410805353224932421421606788555688457073 : Int) * 1099511627776 ≤ (3844378073112 : Int) * 126209118637336561665987250151893833354650081514905361302800332114159604638906349431103263833972456620446531926536231587806385265012346582461020689926402867200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105420319845808497307606621557942165749244839051208593747854217221429502437913453290554507708528366564811758446827858290534135794298023332589385954899934664123136539331869540352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogUp - q11EdgeS004G005082F03LogDown) / q11EdgeS004G005082F03LogDown)) + ((q11EdgeS004G005082F03LogK : Rat) * L2.hi))) = N3.frac (3844378073112) 1099511627776 := root129_rup_cert (3844378073112 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G005082F03LogPositive.lo = N3.frac (1922189036555) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G005082F03LogPositive.hi = N3.frac (480547259139) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3844378073110 : Int) * 549755813888 = (1922189036555 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogK : Rat) * L2.lo))) = q11EdgeS004G005082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3844378073112 : Int) * 137438953472 = (480547259139 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082F03LogY * q11EdgeS004G005082F03LogP6) / ((1 : Rat) - (q11EdgeS004G005082F03LogY ^ 2))))) + ((q11EdgeS004G005082F03LogUp - q11EdgeS004G005082F03LogDown) / q11EdgeS004G005082F03LogDown)) + ((q11EdgeS004G005082F03LogK : Rat) * L2.hi))) = q11EdgeS004G005082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G005082F03LogValue : QI := ⟨((1922189036555 : Rat) / 549755813888), ((480547259139 : Rat) / 137438953472)⟩
theorem q11EdgeS004G005082F03LogValue_exact : logI q11EdgeS004G005082F03LogArgument = q11EdgeS004G005082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082F03LogArgument q11EdgeS004G005082F03LogK q11EdgeS004G005082F03LogPositive q11EdgeS004G005082F03LogValue q11EdgeS004G005082F03LogK_exact q11EdgeS004G005082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03LogArgument = N3.frac (1545769493364574216695075943149474139792681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (1545769493364574216695075943149474139792681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1545769493364574216695075943149474139792680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F03LogPositive.lo = N3.frac (1922189036555) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G005082F03LogPositive.hi = N3.frac (480547259139) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G005082F03LogValue.lo = N3.frac (1922189036555) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G005082F03LogValue.hi = N3.frac (480547259139) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1922189036555 : Int) * 549755813888 = (1922189036555 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G005082F03LogPositive.lo = q11EdgeS004G005082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480547259139 : Int) * 137438953472 = (480547259139 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G005082F03LogPositive.hi = q11EdgeS004G005082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082F03AtanMagnitude : Rat := ((1236337720881530405709 : Rat) / 131295595090000000000)
def q11EdgeS004G005082F03AtanReduced : Rat := ((131295595090000000000 : Rat) / 1236337720881530405709)
def q11EdgeS004G005082F03AtanRatio : Rat := ((131295595090000000000 : Rat) / 1236337720881530405709)
def q11EdgeS004G005082F03AtanDown : Rat := ((29191262031 : Rat) / 274877906944)
def q11EdgeS004G005082F03AtanUp : Rat := ((116765048125 : Rat) / 1099511627776)
def q11EdgeS004G005082F03AtanIndex : Nat := 0
theorem q11EdgeS004G005082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082F03AtanArgument = q11EdgeS004G005082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082F03AtanArgument = N3.frac (1236337720881530405709) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (1236337720881530405709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1236337720881530405709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082F03AtanMagnitude = N3.frac (1236337720881530405709) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1236337720881530405709 : Int) * 131295595090000000000 = (1236337720881530405709 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082F03AtanArgument = q11EdgeS004G005082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082F03AtanMagnitude = q11EdgeS004G005082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G005082F03AtanMagnitude = N3.frac (1236337720881530405709) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (1236337720881530405709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105042125791530405708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (1236337720881530405709 : Int) = (131295595090000000000 : Int) * 1 * (1236337720881530405709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082F03AtanMagnitude) = N3.frac (131295595090000000000) (1236337720881530405709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082F03AtanReduced = N3.frac (131295595090000000000) (1236337720881530405709) := rfl
  have hInt14 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 1236337720881530405709 = (131295595090000000000 : Int) * 1236337720881530405709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082F03AtanMagnitude) = q11EdgeS004G005082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082F03AtanIndex_exact : atIdx q11EdgeS004G005082F03AtanReduced = q11EdgeS004G005082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G005082F03AtanReduced = N3.frac (131295595090000000000) (1236337720881530405709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1236337720881530405709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236337720881530405708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (131295595090000000000 : Int) * 8 < (1 : Int) * 1236337720881530405709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185972960161530405708 rfl
  have hBridge13 : q11EdgeS004G005082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G005082F03AtanIndex]
theorem q11EdgeS004G005082F03AtanRatio_exact : (q11EdgeS004G005082F03AtanReduced - (q11EdgeS004G005082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082F03AtanReduced * ((q11EdgeS004G005082F03AtanIndex : Rat) / 4)) = q11EdgeS004G005082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G005082F03AtanReduced = N3.frac (131295595090000000000) (1236337720881530405709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G005082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G005082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G005082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 1 - (0 : Int) * 1236337720881530405709) * (1236337720881530405709 : Int) = (131295595090000000000 : Int) * 1236337720881530405709 * 1 := rfl
  have hBridge16 : (q11EdgeS004G005082F03AtanReduced - ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (131295595090000000000) (1236337720881530405709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1236337720881530405709 * 1 := rfl
  have hBridge22 : (q11EdgeS004G005082F03AtanReduced * ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082F03AtanReduced * ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (131295595090000000000 : Int) * 1 * (1236337720881530405709 : Int) = (131295595090000000000 : Int) * 1236337720881530405709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F03AtanReduced - ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F03AtanReduced * ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (131295595090000000000) (1236337720881530405709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082F03AtanRatio = N3.frac (131295595090000000000) (1236337720881530405709) := rfl
  have hInt35 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1236337720881530405709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (131295595090000000000 : Int) * 1236337720881530405709 = (131295595090000000000 : Int) * 1236337720881530405709 := rfl
  have hBridge38 : ((q11EdgeS004G005082F03AtanReduced - ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F03AtanReduced * ((q11EdgeS004G005082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082F03AtanDown_exact : rdn q11EdgeS004G005082F03AtanRatio = q11EdgeS004G005082F03AtanDown := by
  have hBridge1 : q11EdgeS004G005082F03AtanRatio = N3.frac (131295595090000000000) (1236337720881530405709) := rfl
  have hInt2 : 0 < (1236337720881530405709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116765048124 : Int) * 1236337720881530405709 ≤ (131295595090000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 976115694459370660084 rfl
  have hInt4 : (131295595090000000000 : Int) * 1099511627776 < ((116765048124 : Int)+1) * 1236337720881530405709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260222026422159745624 rfl
  have hBridge5 : (rdn q11EdgeS004G005082F03AtanRatio) = N3.frac (116765048124) 1099511627776 := root129_rdn_cert (116765048124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116765048124 : Int) * 274877906944 = (29191262031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082F03AtanRatio) = q11EdgeS004G005082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082F03AtanUp_exact : rup q11EdgeS004G005082F03AtanRatio = q11EdgeS004G005082F03AtanUp := by
  have hBridge1 : q11EdgeS004G005082F03AtanRatio = N3.frac (131295595090000000000) (1236337720881530405709) := rfl
  have hInt2 : 0 < (1236337720881530405709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116765048125 : Int)-1) * 1236337720881530405709 < (131295595090000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976115694459370660083 rfl
  have hInt4 : (131295595090000000000 : Int) * 1099511627776 ≤ (116765048125 : Int) * 1236337720881530405709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260222026422159745625 rfl
  have hBridge5 : (rup q11EdgeS004G005082F03AtanRatio) = N3.frac (116765048125) 1099511627776 := root129_rup_cert (116765048125 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F03AtanUp = N3.frac (116765048125) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116765048125 : Int) * 1099511627776 = (116765048125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082F03AtanRatio) = q11EdgeS004G005082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082F03AtanH0 : Rat := ((944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G005082F03AtanH1 : Rat := ((12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G005082F03AtanH2 : Rat := ((32949415560109049650150175132409098380140217492120657313887868870503037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G005082F03AtanH3 : Rat := ((62253131006283102838026589280742046095265983815 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G005082F03AtanH4 : Rat := ((823467332974395037405847 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G005082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F03AtanP1 : Rat := ((852129778962502244961 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G005082F03AtanP2 : Rat := ((726125160194682933572647668870964849891521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G005082F03AtanP3 : Rat := ((618752872255806701775697084326499405656852138063047339818875681 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G005082F03AtanP4 : Rat := ((527257748267753952617317764989564686794463161233642285381464876992615708085467693441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G005082F03AtanP5 : Rat := ((449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G005082F03AtanP6 : Rat := ((382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G005082F03AtanH6_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 6 0 = q11EdgeS004G005082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082F03AtanH5_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 5 1 = q11EdgeS004G005082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-852129778962502244961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH6)) = q11EdgeS004G005082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F03AtanDown ^ 2) 5 0 q11EdgeS004G005082F03AtanH6 q11EdgeS004G005082F03AtanH5 q11EdgeS004G005082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f6e3f0776ebd684 : q11EdgeS004G005082F03AtanH4 = N3.frac (823467332974395037405847) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanH4_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 4 2 = q11EdgeS004G005082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH4 = N3.frac (823467332974395037405847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5f6e3f0776ebd684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-852129778962502244961 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-852129778962502244961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH5) = N3.frac (-852129778962502244961) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-852129778962502244961 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823467332974395037405847 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH5)) = N3.frac (823467332974395037405847) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823467332974395037405847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823467332974395037405847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH5)) = q11EdgeS004G005082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F03AtanDown ^ 2) 4 1 q11EdgeS004G005082F03AtanH5 q11EdgeS004G005082F03AtanH4 q11EdgeS004G005082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb2e59032155d006 : q11EdgeS004G005082F03AtanH3 = N3.frac (62253131006283102838026589280742046095265983815) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanH3_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 3 3 = q11EdgeS004G005082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH3 = N3.frac (62253131006283102838026589280742046095265983815) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb2e59032155d006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F03AtanH4 = N3.frac (823467332974395037405847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5f6e3f0776ebd684
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-852129778962502244961 : Int) * (823467332974395037405847 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-77966781825590275505427625005105700796409663 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH4) = N3.frac (-77966781825590275505427625005105700796409663) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-77966781825590275505427625005105700796409663 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62253131006283102838026589280742046095265983815 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH4)) = N3.frac (62253131006283102838026589280742046095265983815) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62253131006283102838026589280742046095265983815 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62253131006283102838026589280742046095265983815 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH4)) = q11EdgeS004G005082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F03AtanDown ^ 2) 3 2 q11EdgeS004G005082F03AtanH4 q11EdgeS004G005082F03AtanH3 q11EdgeS004G005082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d7d67bada2fe650 : q11EdgeS004G005082F03AtanH2 = N3.frac (32949415560109049650150175132409098380140217492120657313887868870503037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanH2_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 2 4 = q11EdgeS004G005082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH2 = N3.frac (32949415560109049650150175132409098380140217492120657313887868870503037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9d7d67bada2fe650
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F03AtanH3 = N3.frac (62253131006283102838026589280742046095265983815) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb2e59032155d006
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-852129778962502244961 : Int) * (62253131006283102838026589280742046095265983815 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-53047746764107715375917490959817321956148887289865596566355791306215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH3) = N3.frac (-53047746764107715375917490959817321956148887289865596566355791306215) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-53047746764107715375917490959817321956148887289865596566355791306215 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32949415560109049650150175132409098380140217492120657313887868870503037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH3)) = N3.frac (32949415560109049650150175132409098380140217492120657313887868870503037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32949415560109049650150175132409098380140217492120657313887868870503037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32949415560109049650150175132409098380140217492120657313887868870503037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH3)) = q11EdgeS004G005082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F03AtanDown ^ 2) 2 3 q11EdgeS004G005082F03AtanH3 q11EdgeS004G005082F03AtanH2 q11EdgeS004G005082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cab3d2cef2a16ca0 : q11EdgeS004G005082F03AtanH1 = N3.frac (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanH1_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 1 5 = q11EdgeS004G005082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH1 = N3.frac (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cab3d2cef2a16ca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F03AtanH2 = N3.frac (32949415560109049650150175132409098380140217492120657313887868870503037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9d7d67bada2fe650
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-852129778962502244961 : Int) * (32949415560109049650150175132409098380140217492120657313887868870503037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-28077178198179356580931311928482640823580115759579360380226280010814901498018946505868446557 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH2) = N3.frac (-28077178198179356580931311928482640823580115759579360380226280010814901498018946505868446557) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-28077178198179356580931311928482640823580115759579360380226280010814901498018946505868446557 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH2)) = N3.frac (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH2)) = q11EdgeS004G005082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F03AtanDown ^ 2) 1 4 q11EdgeS004G005082F03AtanH2 q11EdgeS004G005082F03AtanH1 q11EdgeS004G005082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c28c968d799588b : q11EdgeS004G005082F03AtanH0 = N3.frac (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanH0_exact : hsum (-q11EdgeS004G005082F03AtanDown ^ 2) 0 6 = q11EdgeS004G005082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge8 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (-852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F03AtanH0 = N3.frac (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9c28c968d799588b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F03AtanH1 = N3.frac (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cab3d2cef2a16ca0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-852129778962502244961 : Int) * (12463910079625896221670831504816321549606304957703429222777946327990544102048097270572122496489 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3540289647053372901018455273221440344866637335486077793651339575179480756423173200898733392282047297725118113480643 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH1) = N3.frac (-3540289647053372901018455273221440344866637335486077793651339575179480756423173200898733392282047297725118113480643) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3540289647053372901018455273221440344866637335486077793651339575179480756423173200898733392282047297725118113480643 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH1)) = N3.frac (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F03AtanDown ^ 2)) * q11EdgeS004G005082F03AtanH1)) = q11EdgeS004G005082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F03AtanDown ^ 2) 0 5 q11EdgeS004G005082F03AtanH1 q11EdgeS004G005082F03AtanH0 q11EdgeS004G005082F03AtanH1_exact hBridge33
theorem q11EdgeS004G005082F03AtanP0_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2b19f3f3e354808 : q11EdgeS004G005082F03AtanP1 = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanP1_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP1 = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f2b19f3f3e354808
  have hBridge2 : q11EdgeS004G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge10 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (852129778962502244961 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03AtanP0 * (q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (852129778962502244961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (852129778962502244961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F03AtanP0 * (q11EdgeS004G005082F03AtanDown ^ 2)) = q11EdgeS004G005082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03AtanDown ^ 2) 0 q11EdgeS004G005082F03AtanP0 q11EdgeS004G005082F03AtanP1 q11EdgeS004G005082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_438b27782a2c4fa4 : q11EdgeS004G005082F03AtanP2 = N3.frac (726125160194682933572647668870964849891521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanP2_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP2 = N3.frac (726125160194682933572647668870964849891521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_438b27782a2c4fa4
  have hBridge2 : q11EdgeS004G005082F03AtanP1 = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f2b19f3f3e354808
  have hBridge3 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge10 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (852129778962502244961 : Int) * (852129778962502244961 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (726125160194682933572647668870964849891521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03AtanP1 * (q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (726125160194682933572647668870964849891521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726125160194682933572647668870964849891521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (726125160194682933572647668870964849891521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F03AtanP1 * (q11EdgeS004G005082F03AtanDown ^ 2)) = q11EdgeS004G005082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03AtanDown ^ 2) 1 q11EdgeS004G005082F03AtanP1 q11EdgeS004G005082F03AtanP2 q11EdgeS004G005082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6b3fae4e8861f28 : q11EdgeS004G005082F03AtanP3 = N3.frac (618752872255806701775697084326499405656852138063047339818875681) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanP3_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP3 = N3.frac (618752872255806701775697084326499405656852138063047339818875681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a6b3fae4e8861f28
  have hBridge2 : q11EdgeS004G005082F03AtanP2 = N3.frac (726125160194682933572647668870964849891521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_438b27782a2c4fa4
  have hBridge3 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge10 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726125160194682933572647668870964849891521 : Int) * (852129778962502244961 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (618752872255806701775697084326499405656852138063047339818875681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03AtanP2 * (q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (618752872255806701775697084326499405656852138063047339818875681) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618752872255806701775697084326499405656852138063047339818875681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (618752872255806701775697084326499405656852138063047339818875681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F03AtanP2 * (q11EdgeS004G005082F03AtanDown ^ 2)) = q11EdgeS004G005082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03AtanDown ^ 2) 2 q11EdgeS004G005082F03AtanP2 q11EdgeS004G005082F03AtanP3 q11EdgeS004G005082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ed2c1d0063c0855 : q11EdgeS004G005082F03AtanP4 = N3.frac (527257748267753952617317764989564686794463161233642285381464876992615708085467693441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanP4_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP4 = N3.frac (527257748267753952617317764989564686794463161233642285381464876992615708085467693441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7ed2c1d0063c0855
  have hBridge2 : q11EdgeS004G005082F03AtanP3 = N3.frac (618752872255806701775697084326499405656852138063047339818875681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a6b3fae4e8861f28
  have hBridge3 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge10 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (618752872255806701775697084326499405656852138063047339818875681 : Int) * (852129778962502244961 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (527257748267753952617317764989564686794463161233642285381464876992615708085467693441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03AtanP3 * (q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (527257748267753952617317764989564686794463161233642285381464876992615708085467693441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527257748267753952617317764989564686794463161233642285381464876992615708085467693441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (527257748267753952617317764989564686794463161233642285381464876992615708085467693441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F03AtanP3 * (q11EdgeS004G005082F03AtanDown ^ 2)) = q11EdgeS004G005082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03AtanDown ^ 2) 3 q11EdgeS004G005082F03AtanP3 q11EdgeS004G005082F03AtanP4 q11EdgeS004G005082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4689ebaed13a255f : q11EdgeS004G005082F03AtanP5 = N3.frac (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanP5_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP5 = N3.frac (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4689ebaed13a255f
  have hBridge2 : q11EdgeS004G005082F03AtanP4 = N3.frac (527257748267753952617317764989564686794463161233642285381464876992615708085467693441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7ed2c1d0063c0855
  have hBridge3 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge10 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527257748267753952617317764989564686794463161233642285381464876992615708085467693441 : Int) * (852129778962502244961 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03AtanP4 * (q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F03AtanP4 * (q11EdgeS004G005082F03AtanDown ^ 2)) = q11EdgeS004G005082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03AtanDown ^ 2) 4 q11EdgeS004G005082F03AtanP4 q11EdgeS004G005082F03AtanP5 q11EdgeS004G005082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc296369f06547e6 : q11EdgeS004G005082F03AtanP6 = N3.frac (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanP6_exact : (q11EdgeS004G005082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G005082F03AtanP6 = N3.frac (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cc296369f06547e6
  have hBridge2 : q11EdgeS004G005082F03AtanP5 = N3.frac (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4689ebaed13a255f
  have hBridge3 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29191262031 : Int) * (29191262031 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (852129778962502244961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F03AtanDown ^ 2) = (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanDown) := pow_two q11EdgeS004G005082F03AtanDown
  have hBridge10 : (q11EdgeS004G005082F03AtanDown ^ 2) = N3.frac (852129778962502244961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (449292028487667826583212494355363499403568444989001430245713916864993507334346727889866680294601035000801 : Int) * (852129778962502244961 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F03AtanP5 * (q11EdgeS004G005082F03AtanDown ^ 2)) = N3.frac (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F03AtanP5 * (q11EdgeS004G005082F03AtanDown ^ 2)) = q11EdgeS004G005082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F03AtanDown ^ 2) 5 q11EdgeS004G005082F03AtanP5 q11EdgeS004G005082F03AtanP6 q11EdgeS004G005082F03AtanP5_exact hBridge19
def q11EdgeS004G005082F03AtanSeries : QI := ⟨((27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Rat) / (5005 * 2 ^ 494)), ((27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G005082F03AtanShifted : QI := ⟨((27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Rat) / (5005 * 2 ^ 494)), ((27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G005082F03AtanPositive : QI := ⟨((7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS004G005082F03AtanValue : QI := ⟨((402694946041 : Rat) / 274877906944), ((805389892083 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3bd0574cb3323c1c : q11EdgeS004G005082F03AtanSeries.lo = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a6e00ca313222ce : q11EdgeS004G005082F03AtanSeries.hi = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanSeries_exact : atser q11EdgeS004G005082F03AtanRatio = q11EdgeS004G005082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082F03AtanRatio q11EdgeS004G005082F03AtanDown q11EdgeS004G005082F03AtanUp q11EdgeS004G005082F03AtanH0 q11EdgeS004G005082F03AtanP6 q11EdgeS004G005082F03AtanSeries
    q11EdgeS004G005082F03AtanDown_exact q11EdgeS004G005082F03AtanUp_exact q11EdgeS004G005082F03AtanH0_exact q11EdgeS004G005082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03AtanDown = N3.frac (29191262031) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G005082F03AtanUp = N3.frac (116765048125) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082F03AtanH0 = N3.frac (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9c28c968d799588b
  have hBridge7 : q11EdgeS004G005082F03AtanP6 = N3.frac (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cc296369f06547e6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (29191262031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29191262031 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29191262031 : Int) * (944570484453688783144445947136484266839864588860088732653854470464483199370228457136257048365886235309184367903277117 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (27573204518436241153295057765177086353431411529972933792809371869469479351813553072597331369419225456446525184353668385953244627 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanH0) = N3.frac (27573204518436241153295057765177086353431411529972933792809371869469479351813553072597331369419225456446525184353668385953244627) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29191262031 : Int) * (382855116924810646866557210131455811748407820123414614033296392994816864206975018973816447145396624700348742988283098933213761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) = N3.frac (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) / (13 : Rat)) = N3.frac (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27573204518436241153295057765177086353431411529972933792809371869469479351813553072597331369419225456446525184353668385953244627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanH0) - ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) / (13 : Rat))) = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27573204518436241153295057765177086353431411529972933792809371869469479351813553072597331369419225456446525184353668385953244627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11176024038061290517740280611799654556245580924272110756700684766598851907923552796735872636718734827050847013652445903768139466286008591 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27083841583384320384573242886904478842112799415398799992687755617674953558962379427127808079687317689393099336376532774597263218918676710495411706077071 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanH0) + ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) / (13 : Rat))) = N3.frac (27083841583384320384573242886904478842112799415398799992687755617674953558962379427127808079687317689393099336376532774597263218918676710495411706077071) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116765048125 : Int) * 274877906944 - (29191262031 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G005082F03AtanUp - q11EdgeS004G005082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((27083841583384320384573242886904478842112799415398799992687755617674953558962379427127808079687317689393099336376532774597263218918676710495411706077071 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanH0) + ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F03AtanUp - q11EdgeS004G005082F03AtanDown)) = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082F03AtanSeries.lo = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3bd0574cb3323c1c
  have hBridge52 : q11EdgeS004G005082F03AtanSeries.hi = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a6e00ca313222ce
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanH0) - ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) / (13 : Rat))) = q11EdgeS004G005082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanH0) + ((q11EdgeS004G005082F03AtanDown * q11EdgeS004G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F03AtanUp - q11EdgeS004G005082F03AtanDown)) = q11EdgeS004G005082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_39905b4973f63b12 : q11EdgeS004G005082F03AtanShifted.lo = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0486b03936475f52 : q11EdgeS004G005082F03AtanShifted.hi = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanShifted_exact : atanS q11EdgeS004G005082F03AtanReduced = q11EdgeS004G005082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082F03AtanReduced q11EdgeS004G005082F03AtanRatio q11EdgeS004G005082F03AtanIndex q11EdgeS004G005082F03AtanSeries q11EdgeS004G005082F03AtanShifted
    q11EdgeS004G005082F03AtanIndex_exact q11EdgeS004G005082F03AtanRatio_exact q11EdgeS004G005082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03AtanSeries.lo = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3bd0574cb3323c1c
  have hBridge5 : q11EdgeS004G005082F03AtanSeries.hi = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a6e00ca313222ce
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G005082F03AtanSeries.lo) = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G005082F03AtanSeries.hi) = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G005082F03AtanShifted.lo = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39905b4973f63b12
  have hBridge17 : q11EdgeS004G005082F03AtanShifted.hi = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0486b03936475f52
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G005082F03AtanSeries.lo) = q11EdgeS004G005082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G005082F03AtanSeries.hi) = q11EdgeS004G005082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G005082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d4272a766c2341ae : q11EdgeS004G005082F03AtanPositive.lo = N3.frac (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d94ac042be0a4953 : q11EdgeS004G005082F03AtanPositive.hi = N3.frac (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F03AtanPositive_exact : atanP q11EdgeS004G005082F03AtanMagnitude = q11EdgeS004G005082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082F03AtanMagnitude q11EdgeS004G005082F03AtanReduced q11EdgeS004G005082F03AtanShifted q11EdgeS004G005082F03AtanPositive
    q11EdgeS004G005082F03AtanReduced_exact q11EdgeS004G005082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03AtanMagnitude = N3.frac (1236337720881530405709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (1236337720881530405709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105042125791530405708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082F03AtanShifted.lo = N3.frac (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39905b4973f63b12
  have hBridge24 : q11EdgeS004G005082F03AtanShifted.hi = N3.frac (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0486b03936475f52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (27083841583617141364739611686085238244255485027842958393343117338744320499563921803896291702487163206757732081696956225518182401034346514089089552686991 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F03AtanShifted.hi) = N3.frac (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (27083841583375714846063935693205818826041713681390490895376066092392294031692098311158706944033831067462825910559703622396750835572775243106371479462001 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F03AtanShifted.lo) = N3.frac (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082F03AtanPositive.lo = N3.frac (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4272a766c2341ae
  have hBridge46 : q11EdgeS004G005082F03AtanPositive.hi = N3.frac (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d94ac042be0a4953
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F03AtanShifted.hi) = q11EdgeS004G005082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F03AtanShifted.lo) = q11EdgeS004G005082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082F03AtanValue_exact : atanI q11EdgeS004G005082F03AtanArgument = q11EdgeS004G005082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082F03AtanArgument q11EdgeS004G005082F03AtanMagnitude q11EdgeS004G005082F03AtanPositive q11EdgeS004G005082F03AtanValue
    q11EdgeS004G005082F03AtanMagnitude_exact q11EdgeS004G005082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03AtanArgument = N3.frac (1236337720881530405709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (1236337720881530405709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1236337720881530405709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F03AtanPositive.lo = N3.frac (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4272a766c2341ae
  have hBridge10 : q11EdgeS004G005082F03AtanPositive.hi = N3.frac (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d94ac042be0a4953
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1610779784164 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1836733773299923891862198055222458732658023805667661561864980600328820196271689290151948503680338374139349513105658690110660833923920235567504331565709442032894738432 rfl
  have hInt13 : (7153002322794380978532621262718203575763542412495670104831860717124721836186057910887459763433081160246475358172293641772661576390317326186621259895908919487888587757 : Int) * 1099511627776 < ((1610779784164 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3045876068678682707533081362000915442426892976844269878775669581835237788976100375067467760642404537002817296351416356011750765536966598169365146834290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS004G005082F03AtanPositive.lo) = N3.frac (1610779784164) 1099511627776 := root129_rdn_cert (1610779784164 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1610779784166 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2017205023101061366402599948804752671536062153335395047946752071870636035770984726738997312780858474055639077297191927786245449111740402219494170998469607343075098623 rfl
  have hInt17 : (7153002322798985823960241632959274499885506818966942987249930779216298111505102521751923561478013119652263490426548435336883602100611797009402470596021543048662778899 : Int) * 1099511627776 ≤ (1610779784166 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2865404818877545232992679468418621503548854629176536392693898110293421949476804938480418951541884437086527732159883118336166150349146431517375307401530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS004G005082F03AtanPositive.hi) = N3.frac (1610779784166) 1099511627776 := root129_rup_cert (1610779784166 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082F03AtanValue.lo = N3.frac (402694946041) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G005082F03AtanValue.hi = N3.frac (805389892083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610779784164 : Int) * 274877906944 = (402694946041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082F03AtanPositive.lo) = q11EdgeS004G005082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610779784166 : Int) * 549755813888 = (805389892083 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082F03AtanPositive.hi) = q11EdgeS004G005082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082F03 : EV := ⟨⟨((2838240198921 : Rat) / 549755813888), ((2838240198925 : Rat) / 549755813888)⟩, ⟨((1922189036555 : Rat) / 1099511627776), ((480547259139 : Rat) / 274877906944)⟩, ⟨((402694946041 : Rat) / 274877906944), ((805389892083 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G005082F03AtU_exact : edge q11EdgeS004G005082F03U q11EdgeS004G005082Y = q11EdgeS004G005082F03 := by
  refine q11Edge082_exact q11EdgeS004G005082F03U q11EdgeS004G005082Y q11EdgeS004G005082F03LogArgument q11EdgeS004G005082F03AtanArgument q11EdgeS004G005082F03LogValue q11EdgeS004G005082F03AtanValue q11EdgeS004G005082F03
    q11EdgeS004G005082F03LogArgument_exact q11EdgeS004G005082F03AtanArgument_exact q11EdgeS004G005082F03LogValue_exact q11EdgeS004G005082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F03U = N3.frac (1236337720881530405709) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (1236337720881530405709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1236337720881530405709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082F03LogValue.lo = N3.frac (1922189036555) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G005082F03LogValue.hi = N3.frac (480547259139) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1922189036555 : Int) * (1099511627776 : Int) = (1922189036555 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) = N3.frac (1922189036555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480547259139 : Int) * (274877906944 : Int) = (480547259139 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) = N3.frac (480547259139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082F03AtanValue.lo = N3.frac (402694946041) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G005082F03AtanValue.hi = N3.frac (805389892083) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1922189036555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (822677408779 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) - (1 : Rat)) = N3.frac (822677408779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1236337720881530405709 : Int) * (822677408779 : Int) * (237974032614752260443948974080000 : Int) = (1017107112590551993808580708319311 : Int) * 216436121822655205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) - (1 : Rat))) = N3.frac (1017107112590551993808580708319311) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (402694946041 : Int) * (92958606490137601735917568 : Int) = (82612613406544585216703125 : Int) * 43287224364531041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.lo) = N3.frac (82612613406544585216703125) (92958606490137601735917568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1017107112590551993808580708319311 : Int) * 92958606490137601735917568 + (82612613406544585216703125 : Int) * 237974032614752260443948974080000) * (237974032614752260443948974080000 : Int) = (1228595402911306131963340708319311 : Int) * 237974032614752260443948974080000 * 92958606490137601735917568 := rfl
  have hBridge57 : ((q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.lo)) = N3.frac (1228595402911306131963340708319311) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480547259139 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (205669352195 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) - (1 : Rat)) = N3.frac (205669352195) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11898701630737613022197448704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1236337720881530405709 : Int) * (205669352195 : Int) * (11898701630737613022197448704000 : Int) = (50855355629589416576473111936251 : Int) * 216436121822655205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) - (1 : Rat))) = N3.frac (50855355629589416576473111936251) (11898701630737613022197448704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (805389892083 : Int) * (185917212980275203471835136 : Int) = (165225226813294319800734375 : Int) * 43287224364531041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.hi) = N3.frac (165225226813294319800734375) (185917212980275203471835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11898701630737613022197448704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11898701630737613022197448704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50855355629589416576473111936251 : Int) * 185917212980275203471835136 + (165225226813294319800734375 : Int) * 11898701630737613022197448704000) * (11898701630737613022197448704000 : Int) = (61429770145640253043720111936251 : Int) * 11898701630737613022197448704000 * 185917212980275203471835136 := rfl
  have hBridge77 : ((q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.hi)) = N3.frac (61429770145640253043720111936251) (11898701630737613022197448704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (237974032614752260443948974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5676480397842 : Int) * 237974032614752260443948974080000 ≤ (1228595402911306131963340708319311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66779626126733035864316849422336 rfl
  have hInt80 : (1228595402911306131963340708319311 : Int) * 1099511627776 < ((5676480397842 : Int)+1) * 237974032614752260443948974080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171194406488019224579632124657663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.lo))) = N3.frac (5676480397842) 1099511627776 := root129_rdn_cert (5676480397842 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11898701630737613022197448704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5676480397850 : Int)-1) * 11898701630737613022197448704000 < (61429770145640253043720111936251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2452558237261882061574715211775 rfl
  have hInt84 : (61429770145640253043720111936251 : Int) * 1099511627776 ≤ (5676480397850 : Int) * 11898701630737613022197448704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9446143393475730960622733492224 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.hi))) = N3.frac (5676480397850) 1099511627776 := root129_rup_cert (5676480397850 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082F03.g.lo = N3.frac (2838240198921) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5676480397842 : Int) * 549755813888 = (2838240198921 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.lo))) = q11EdgeS004G005082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082F03.g.hi = N3.frac (2838240198925) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5676480397850 : Int) * 549755813888 = (2838240198925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F03AtanValue.hi))) = q11EdgeS004G005082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082F03.l.lo = N3.frac (1922189036555) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1922189036555 : Int) * 1099511627776 = (1922189036555 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.lo) = q11EdgeS004G005082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082F03.l.hi = N3.frac (480547259139) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480547259139 : Int) * 274877906944 = (480547259139 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F03LogValue.hi) = q11EdgeS004G005082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082F03.a.lo = N3.frac (402694946041) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (402694946041 : Int) * 274877906944 = (402694946041 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G005082F03AtanValue.lo = q11EdgeS004G005082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082F03.a.hi = N3.frac (805389892083) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805389892083 : Int) * 549755813888 = (805389892083 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G005082F03AtanValue.hi = q11EdgeS004G005082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082F03_exact : edge (q11EdgeS004G005082X + frequencyEdge 3) q11EdgeS004G005082Y = q11EdgeS004G005082F03 := by
  rw [q11EdgeS004G005082F03U_exact]
  exact q11EdgeS004G005082F03AtU_exact

end Li2Lean.P0.Q11Data
end
