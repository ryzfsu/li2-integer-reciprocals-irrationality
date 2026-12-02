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
def q11EdgeS004G005082F02U : Rat := ((1019901599058875200709 : Rat) / 216436121822655205000)
def q11EdgeS004G005082F02LogArgument : Rat := ((1057437805052887855800676356640525034102681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082F02AtanArgument : Rat := ((1019901599058875200709 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082F02U_exact : q11EdgeS004G005082X + frequencyEdge 2 = q11EdgeS004G005082F02U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 2 + (5 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (1019901599058875200709 : Int) * 216436121822655205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G005082X + frequencyEdge 2) = N3.frac (1019901599058875200709) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082F02U = N3.frac (1019901599058875200709) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019901599058875200709 : Int) * 216436121822655205000 = (1019901599058875200709 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X + frequencyEdge 2) = q11EdgeS004G005082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082F02LogArgument_exact : q11EdgeS004G005082F02U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082F02LogArgument := by
  have hBridge1 : q11EdgeS004G005082F02U = N3.frac (1019901599058875200709) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1019901599058875200709 : Int) * (1019901599058875200709 : Int) * (46844594829631244658081196313592025000000 : Int) = (1040199271762850623692576356640525034102681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082F02U * q11EdgeS004G005082F02U) = N3.frac (1040199271762850623692576356640525034102681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02U ^ 2) = (q11EdgeS004G005082F02U * q11EdgeS004G005082F02U) := pow_two q11EdgeS004G005082F02U
  have hBridge8 : (q11EdgeS004G005082F02U ^ 2) = N3.frac (1040199271762850623692576356640525034102681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1040199271762850623692576356640525034102681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (1057437805052887855800676356640525034102681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082F02U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (1057437805052887855800676356640525034102681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082F02LogArgument = N3.frac (1057437805052887855800676356640525034102681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1057437805052887855800676356640525034102681 : Int) * 46844594829631244658081196313592025000000 = (1057437805052887855800676356640525034102681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082F02U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082F02AtanArgument_exact : q11EdgeS004G005082F02U / q11EdgeS004G005082Y = q11EdgeS004G005082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G005082F02U = N3.frac (1019901599058875200709) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1019901599058875200709 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (1019901599058875200709 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082F02U / q11EdgeS004G005082Y) = N3.frac (1019901599058875200709) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082F02AtanArgument = N3.frac (1019901599058875200709) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019901599058875200709 : Int) * 131295595090000000000 = (1019901599058875200709 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082F02U / q11EdgeS004G005082Y) = q11EdgeS004G005082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082F02LogK : Int := 5
def q11EdgeS004G005082F02LogDown : Rat := ((775613204771 : Rat) / 1099511627776)
def q11EdgeS004G005082F02LogUp : Rat := ((193903301193 : Rat) / 274877906944)
def q11EdgeS004G005082F02LogY : Rat := ((-323898423005 : Rat) / 1875124832547)
theorem q11EdgeS004G005082F02LogK_exact : logRed q11EdgeS004G005082F02LogArgument = q11EdgeS004G005082F02LogK := by
  have hBridge1 : q11EdgeS004G005082F02LogArgument = N3.frac (1057437805052887855800676356640525034102681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23331084192285545040355751062978027792279 : Int) * 1057437805052887855800676356640525034102681 + (526659917702799018000704607605861344811049 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082F02LogArgument.num = (1057437805052887855800676356640525034102681 : Int) ∧ q11EdgeS004G005082F02LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-23331084192285545040355751062978027792279) (526659917702799018000704607605861344811049) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1057437805052887855800676356640525034102681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1057437805052887855800676356640525034102681 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1057437805052887855800676356640525034102681 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749513517274099914529299141017472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057437805052887855800676356640525034102681 : Int) * 1 * (749513517274099914529299141017472400000000 : Int) = (1057437805052887855800676356640525034102681 : Int) * 46844594829631244658081196313592025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082F02LogArgument / pow2z (4 : Int)) = N3.frac (1057437805052887855800676356640525034102681) (749513517274099914529299141017472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (749513517274099914529299141017472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749513517274099914529299141017472399999999 rfl
  have hInt41 : (4 : Int) * 749513517274099914529299141017472400000000 < (1057437805052887855800676356640525034102681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174259346062263909284832505851685502308042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G005082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1057437805052887855800676356640525034102681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G005082F02LogDown_exact : rdn (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK) = q11EdgeS004G005082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogArgument = N3.frac (1057437805052887855800676356640525034102681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1499027034548199829058598282034944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1057437805052887855800676356640525034102681 : Int) * 1 * (1499027034548199829058598282034944800000000 : Int) = (1057437805052887855800676356640525034102681 : Int) * 46844594829631244658081196313592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK) = N3.frac (1057437805052887855800676356640525034102681) (1499027034548199829058598282034944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1499027034548199829058598282034944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (775613204771 : Int) * 1499027034548199829058598282034944800000000 ≤ (1057437805052887855800676356640525034102681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1283478615930239209382335393435057035667456 rfl
  have hInt18 : (1057437805052887855800676356640525034102681 : Int) * 1099511627776 < ((775613204771 : Int)+1) * 1499027034548199829058598282034944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215548418617960619676262888599887764332543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK)) = N3.frac (775613204771) 1099511627776 := root129_rdn_cert (775613204771 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F02LogDown = N3.frac (775613204771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775613204771 : Int) * 1099511627776 = (775613204771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK)) = q11EdgeS004G005082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F02LogUp_exact : rup (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK) = q11EdgeS004G005082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogArgument = N3.frac (1057437805052887855800676356640525034102681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1499027034548199829058598282034944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1057437805052887855800676356640525034102681 : Int) * 1 * (1499027034548199829058598282034944800000000 : Int) = (1057437805052887855800676356640525034102681 : Int) * 46844594829631244658081196313592025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK) = N3.frac (1057437805052887855800676356640525034102681) (1499027034548199829058598282034944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1499027034548199829058598282034944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((775613204772 : Int)-1) * 1499027034548199829058598282034944800000000 < (1057437805052887855800676356640525034102681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283478615930239209382335393435057035667455 rfl
  have hInt18 : (1057437805052887855800676356640525034102681 : Int) * 1099511627776 ≤ (775613204772 : Int) * 1499027034548199829058598282034944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215548418617960619676262888599887764332544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK)) = N3.frac (775613204772) 1099511627776 := root129_rup_cert (775613204772 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F02LogUp = N3.frac (193903301193) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775613204772 : Int) * 274877906944 = (193903301193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082F02LogArgument / pow2z q11EdgeS004G005082F02LogK)) = q11EdgeS004G005082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F02LogY_exact : logCoordinate q11EdgeS004G005082F02LogDown = q11EdgeS004G005082F02LogY := by
  have hBridge1 : q11EdgeS004G005082F02LogDown = N3.frac (775613204771) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((775613204771 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323898423005 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082F02LogDown - (1 : Rat)) = N3.frac (-323898423005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((775613204771 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1875124832547 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082F02LogDown + (1 : Rat)) = N3.frac (1875124832547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-323898423005 : Int) * 1099511627776 * (1875124832547 : Int) = (-323898423005 : Int) * 1099511627776 * (1875124832547 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082F02LogDown - (1 : Rat)) / (q11EdgeS004G005082F02LogDown + (1 : Rat))) = N3.frac (-323898423005) (1875124832547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082F02LogDown = ((q11EdgeS004G005082F02LogDown - (1 : Rat)) / (q11EdgeS004G005082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082F02LogDown = N3.frac (-323898423005) (1875124832547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt23 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-323898423005 : Int) * 1875124832547 = (-323898423005 : Int) * 1875124832547 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082F02LogDown = q11EdgeS004G005082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082F02LogH0 : Rat := ((13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916 : Rat) / 13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591)
def q11EdgeS004G005082F02LogH1 : Rat := ((1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413 : Rat) / 3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199)
def q11EdgeS004G005082F02LogH2 : Rat := ((1140051622370581015224718112654929690158287293940560508848862416184405544736 : Rat) / 5578540449705338334469385955949385088124382743126504423064247091559752725555)
def q11EdgeS004G005082F02LogH3 : Rat := ((46408328485440199929071105385858841458897307307597 : Rat) / 317314714448008809614899810692765011655953344888479)
def q11EdgeS004G005082F02LogH4 : Rat := ((1467452452214988737579612 : Rat) / 12892341504659520898526433)
def q11EdgeS004G005082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F02LogP1 : Rat := ((104910188425125913230025 : Rat) / 3516093137634414790507209)
def q11EdgeS004G005082F02LogP2 : Rat := ((11006147635395423141999262089062745328561500625 : Rat) / 12362910952519823751229862754263571882699480969681)
def q11EdgeS004G005082F02LogP3 : Rat := ((1154657022264087860808652770720442505392975984258718424055554806265625 : Rat) / 43469146361340298710151059397008195491878307089297437062838289025140930329)
def q11EdgeS004G005082F02LogP4 : Rat := ((121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625 : Rat) / 152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761)
def q11EdgeS004G005082F02LogP5 : Rat := ((12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625 : Rat) / 537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049)
def q11EdgeS004G005082F02LogP6 : Rat := ((1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625 : Rat) / 1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241)
theorem q11EdgeS004G005082F02LogH6_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 6 0 = q11EdgeS004G005082F02LogH6 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082F02LogH5_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 5 1 = q11EdgeS004G005082F02LogH5 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104910188425125913230025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3516093137634414790507209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH6)) = q11EdgeS004G005082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 5 0 q11EdgeS004G005082F02LogH6 q11EdgeS004G005082F02LogH5 q11EdgeS004G005082F02LogH6_exact hBridge32
theorem q11EdgeS004G005082F02LogH4_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 4 2 = q11EdgeS004G005082F02LogH4 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH4 = N3.frac (1467452452214988737579612) (12892341504659520898526433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38677024513978562695579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104910188425125913230025 : Int) * (1 : Int) * (38677024513978562695579299 : Int) = (104910188425125913230025 : Int) * 3516093137634414790507209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH5) = N3.frac (104910188425125913230025) (38677024513978562695579299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38677024513978562695579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12892341504659520898526433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38677024513978562695579299 + (104910188425125913230025 : Int) * 9) * (12892341504659520898526433 : Int) = (1467452452214988737579612 : Int) * 9 * 38677024513978562695579299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH5)) = N3.frac (1467452452214988737579612) (12892341504659520898526433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12892341504659520898526433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12892341504659520898526433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1467452452214988737579612 : Int) * 12892341504659520898526433 = (1467452452214988737579612 : Int) * 12892341504659520898526433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH5)) = q11EdgeS004G005082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 4 1 q11EdgeS004G005082F02LogH5 q11EdgeS004G005082F02LogH4 q11EdgeS004G005082F02LogH5_exact hBridge32
theorem q11EdgeS004G005082F02LogH3_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 3 3 = q11EdgeS004G005082F02LogH3 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH3 = N3.frac (46408328485440199929071105385858841458897307307597) (317314714448008809614899810692765011655953344888479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F02LogH4 = N3.frac (1467452452214988737579612) (12892341504659520898526433) := rfl
  have hInt19 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12892341504659520898526433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45330673492572687087842830098966430236564763555497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104910188425125913230025 : Int) * (1467452452214988737579612 : Int) * (45330673492572687087842830098966430236564763555497 : Int) = (153950713266787548746896469556058746047506250300 : Int) * 3516093137634414790507209 * 12892341504659520898526433 := rfl
  have hBridge23 : ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH4) = N3.frac (153950713266787548746896469556058746047506250300) (45330673492572687087842830098966430236564763555497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45330673492572687087842830098966430236564763555497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317314714448008809614899810692765011655953344888479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45330673492572687087842830098966430236564763555497 + (153950713266787548746896469556058746047506250300 : Int) * 7) * (317314714448008809614899810692765011655953344888479 : Int) = (46408328485440199929071105385858841458897307307597 : Int) * 7 * 45330673492572687087842830098966430236564763555497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH4)) = N3.frac (46408328485440199929071105385858841458897307307597) (317314714448008809614899810692765011655953344888479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317314714448008809614899810692765011655953344888479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317314714448008809614899810692765011655953344888479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46408328485440199929071105385858841458897307307597 : Int) * 317314714448008809614899810692765011655953344888479 = (46408328485440199929071105385858841458897307307597 : Int) * 317314714448008809614899810692765011655953344888479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH4)) = q11EdgeS004G005082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 3 2 q11EdgeS004G005082F02LogH4 q11EdgeS004G005082F02LogH3 q11EdgeS004G005082F02LogH4_exact hBridge32
theorem q11EdgeS004G005082F02LogH2_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 2 4 = q11EdgeS004G005082F02LogH2 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH2 = N3.frac (1140051622370581015224718112654929690158287293940560508848862416184405544736) (5578540449705338334469385955949385088124382743126504423064247091559752725555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F02LogH3 = N3.frac (46408328485440199929071105385858841458897307307597) (317314714448008809614899810692765011655953344888479) := rfl
  have hInt19 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317314714448008809614899810692765011655953344888479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1115708089941067666893877191189877017624876548625300884612849418311950545111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104910188425125913230025 : Int) * (46408328485440199929071105385858841458897307307597 : Int) * (1115708089941067666893877191189877017624876548625300884612849418311950545111 : Int) = (4868706485902669666168184293010534506682149063051924847202599574490999925 : Int) * 3516093137634414790507209 * 317314714448008809614899810692765011655953344888479 := rfl
  have hBridge23 : ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH3) = N3.frac (4868706485902669666168184293010534506682149063051924847202599574490999925) (1115708089941067666893877191189877017624876548625300884612849418311950545111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1115708089941067666893877191189877017624876548625300884612849418311950545111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5578540449705338334469385955949385088124382743126504423064247091559752725555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1115708089941067666893877191189877017624876548625300884612849418311950545111 + (4868706485902669666168184293010534506682149063051924847202599574490999925 : Int) * 5) * (5578540449705338334469385955949385088124382743126504423064247091559752725555 : Int) = (1140051622370581015224718112654929690158287293940560508848862416184405544736 : Int) * 5 * 1115708089941067666893877191189877017624876548625300884612849418311950545111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH3)) = N3.frac (1140051622370581015224718112654929690158287293940560508848862416184405544736) (5578540449705338334469385955949385088124382743126504423064247091559752725555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5578540449705338334469385955949385088124382743126504423064247091559752725555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5578540449705338334469385955949385088124382743126504423064247091559752725555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1140051622370581015224718112654929690158287293940560508848862416184405544736 : Int) * 5578540449705338334469385955949385088124382743126504423064247091559752725555 = (1140051622370581015224718112654929690158287293940560508848862416184405544736 : Int) * 5578540449705338334469385955949385088124382743126504423064247091559752725555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH3)) = q11EdgeS004G005082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 2 3 q11EdgeS004G005082F02LogH3 q11EdgeS004G005082F02LogH2 q11EdgeS004G005082F02LogH3_exact hBridge32
theorem q11EdgeS004G005082F02LogH1_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 1 5 = q11EdgeS004G005082F02LogH1 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH1 = N3.frac (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413) (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F02LogH2 = N3.frac (1140051622370581015224718112654929690158287293940560508848862416184405544736) (5578540449705338334469385955949385088124382743126504423064247091559752725555) := rfl
  have hInt19 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5578540449705338334469385955949385088124382743126504423064247091559752725555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104910188425125913230025 : Int) * (1140051622370581015224718112654929690158287293940560508848862416184405544736 : Int) * (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) = (23920606103453629413224178463860387751683458421622933228030001702566974621247426243794445879179680 : Int) * 3516093137634414790507209 * 5578540449705338334469385955949385088124382743126504423064247091559752725555 := rfl
  have hBridge23 : ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH2) = N3.frac (23920606103453629413224178463860387751683458421622933228030001702566974621247426243794445879179680) (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 + (23920606103453629413224178463860387751683458421622933228030001702566974621247426243794445879179680 : Int) * 3) * (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) = (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413 : Int) * 3 * 3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH2)) = N3.frac (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413) (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413 : Int) * 3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 = (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413 : Int) * 3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH2)) = q11EdgeS004G005082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 1 4 q11EdgeS004G005082F02LogH2 q11EdgeS004G005082F02LogH1 q11EdgeS004G005082F02LogH2_exact hBridge32
theorem q11EdgeS004G005082F02LogH0_exact : hsum (q11EdgeS004G005082F02LogY ^ 2) 0 6 = q11EdgeS004G005082F02LogH0 := by
  have hBridge1 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt2 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge6 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge8 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F02LogH0 = N3.frac (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916) (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F02LogH1 = N3.frac (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413) (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199) := rfl
  have hInt19 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104910188425125913230025 : Int) * (1331565125651783120134998991838110883197333027629024903745299935199652564005178427372650017787581413 : Int) * (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) = (139694748232455029736556616666978220189387829539234215351911287503007575919071052939001556124291707900941252605043483525325 : Int) * 3516093137634414790507209 * 3922933558644988472165324440122751486336948707622205911551809800491256768151793003386566715725205199 := rfl
  have hBridge23 : ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH1) = N3.frac (139694748232455029736556616666978220189387829539234215351911287503007575919071052939001556124291707900941252605043483525325) (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 + (139694748232455029736556616666978220189387829539234215351911287503007575919071052939001556124291707900941252605043483525325 : Int) * 1) * (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) = (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916 : Int) * 1 * 13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH1)) = N3.frac (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916) (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916 : Int) * 13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 = (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916 : Int) * 13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F02LogY ^ 2) * q11EdgeS004G005082F02LogH1)) = q11EdgeS004G005082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 0 5 q11EdgeS004G005082F02LogH1 q11EdgeS004G005082F02LogH0 q11EdgeS004G005082F02LogH1_exact hBridge32
theorem q11EdgeS004G005082F02LogP0_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F02LogP0 := by
  have hBridge1 : q11EdgeS004G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082F02LogP1_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F02LogP1 := by
  have hBridge1 : q11EdgeS004G005082F02LogP1 = N3.frac (104910188425125913230025) (3516093137634414790507209) := rfl
  have hBridge2 : q11EdgeS004G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt4 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge8 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge10 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104910188425125913230025 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1 * 3516093137634414790507209 := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogP0 * (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104910188425125913230025 : Int) * 3516093137634414790507209 = (104910188425125913230025 : Int) * 3516093137634414790507209 := rfl
  have hBridge19 : (q11EdgeS004G005082F02LogP0 * (q11EdgeS004G005082F02LogY ^ 2)) = q11EdgeS004G005082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 0 q11EdgeS004G005082F02LogP0 q11EdgeS004G005082F02LogP1 q11EdgeS004G005082F02LogP0_exact hBridge19
theorem q11EdgeS004G005082F02LogP2_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F02LogP2 := by
  have hBridge1 : q11EdgeS004G005082F02LogP2 = N3.frac (11006147635395423141999262089062745328561500625) (12362910952519823751229862754263571882699480969681) := rfl
  have hBridge2 : q11EdgeS004G005082F02LogP1 = N3.frac (104910188425125913230025) (3516093137634414790507209) := rfl
  have hBridge3 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt4 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge8 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge10 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge9.trans hBridge8
  have hInt11 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12362910952519823751229862754263571882699480969681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104910188425125913230025 : Int) * (104910188425125913230025 : Int) * (12362910952519823751229862754263571882699480969681 : Int) = (11006147635395423141999262089062745328561500625 : Int) * 3516093137634414790507209 * 3516093137634414790507209 := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogP1 * (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (11006147635395423141999262089062745328561500625) (12362910952519823751229862754263571882699480969681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12362910952519823751229862754263571882699480969681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12362910952519823751229862754263571882699480969681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11006147635395423141999262089062745328561500625 : Int) * 12362910952519823751229862754263571882699480969681 = (11006147635395423141999262089062745328561500625 : Int) * 12362910952519823751229862754263571882699480969681 := rfl
  have hBridge19 : (q11EdgeS004G005082F02LogP1 * (q11EdgeS004G005082F02LogY ^ 2)) = q11EdgeS004G005082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 1 q11EdgeS004G005082F02LogP1 q11EdgeS004G005082F02LogP2 q11EdgeS004G005082F02LogP1_exact hBridge19
theorem q11EdgeS004G005082F02LogP3_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F02LogP3 := by
  have hBridge1 : q11EdgeS004G005082F02LogP3 = N3.frac (1154657022264087860808652770720442505392975984258718424055554806265625) (43469146361340298710151059397008195491878307089297437062838289025140930329) := rfl
  have hBridge2 : q11EdgeS004G005082F02LogP2 = N3.frac (11006147635395423141999262089062745328561500625) (12362910952519823751229862754263571882699480969681) := rfl
  have hBridge3 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt4 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge8 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge10 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge9.trans hBridge8
  have hInt11 : (12362910952519823751229862754263571882699480969681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43469146361340298710151059397008195491878307089297437062838289025140930329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11006147635395423141999262089062745328561500625 : Int) * (104910188425125913230025 : Int) * (43469146361340298710151059397008195491878307089297437062838289025140930329 : Int) = (1154657022264087860808652770720442505392975984258718424055554806265625 : Int) * 12362910952519823751229862754263571882699480969681 * 3516093137634414790507209 := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogP2 * (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (1154657022264087860808652770720442505392975984258718424055554806265625) (43469146361340298710151059397008195491878307089297437062838289025140930329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43469146361340298710151059397008195491878307089297437062838289025140930329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43469146361340298710151059397008195491878307089297437062838289025140930329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154657022264087860808652770720442505392975984258718424055554806265625 : Int) * 43469146361340298710151059397008195491878307089297437062838289025140930329 = (1154657022264087860808652770720442505392975984258718424055554806265625 : Int) * 43469146361340298710151059397008195491878307089297437062838289025140930329 := rfl
  have hBridge19 : (q11EdgeS004G005082F02LogP2 * (q11EdgeS004G005082F02LogY ^ 2)) = q11EdgeS004G005082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 2 q11EdgeS004G005082F02LogP2 q11EdgeS004G005082F02LogP3 q11EdgeS004G005082F02LogP2_exact hBridge19
theorem q11EdgeS004G005082F02LogP4_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F02LogP4 := by
  have hBridge1 : q11EdgeS004G005082F02LogP4 = N3.frac (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625) (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761) := rfl
  have hBridge2 : q11EdgeS004G005082F02LogP3 = N3.frac (1154657022264087860808652770720442505392975984258718424055554806265625) (43469146361340298710151059397008195491878307089297437062838289025140930329) := rfl
  have hBridge3 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt4 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge8 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge10 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge9.trans hBridge8
  have hInt11 : (43469146361340298710151059397008195491878307089297437062838289025140930329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1154657022264087860808652770720442505392975984258718424055554806265625 : Int) * (104910188425125913230025 : Int) * (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 : Int) = (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625 : Int) * 43469146361340298710151059397008195491878307089297437062838289025140930329 * 3516093137634414790507209 := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogP3 * (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625) (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625 : Int) * 152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 = (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625 : Int) * 152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 := rfl
  have hBridge19 : (q11EdgeS004G005082F02LogP3 * (q11EdgeS004G005082F02LogY ^ 2)) = q11EdgeS004G005082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 3 q11EdgeS004G005082F02LogP3 q11EdgeS004G005082F02LogP4 q11EdgeS004G005082F02LogP3_exact hBridge19
theorem q11EdgeS004G005082F02LogP5_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F02LogP5 := by
  have hBridge1 : q11EdgeS004G005082F02LogP5 = N3.frac (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625) (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049) := rfl
  have hBridge2 : q11EdgeS004G005082F02LogP4 = N3.frac (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625) (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761) := rfl
  have hBridge3 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt4 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge8 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge10 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge9.trans hBridge8
  have hInt11 : (152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121135285772120264183435254687794756318986265842233316904812576185280901916090942951875390625 : Int) * (104910188425125913230025 : Int) * (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 : Int) = (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625 : Int) * 152841567219934615798649004160626681285855144452813217333187394824334679278641285846229872041241761 * 3516093137634414790507209 := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogP4 * (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625) (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625 : Int) * 537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 = (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625 : Int) * 537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 := rfl
  have hBridge19 : (q11EdgeS004G005082F02LogP4 * (q11EdgeS004G005082F02LogY ^ 2)) = q11EdgeS004G005082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 4 q11EdgeS004G005082F02LogP4 q11EdgeS004G005082F02LogP5 q11EdgeS004G005082F02LogP4_exact hBridge19
theorem q11EdgeS004G005082F02LogP6_exact : (q11EdgeS004G005082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F02LogP6 := by
  have hBridge1 : q11EdgeS004G005082F02LogP6 = N3.frac (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625) (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241) := rfl
  have hBridge2 : q11EdgeS004G005082F02LogP5 = N3.frac (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625) (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049) := rfl
  have hBridge3 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hInt4 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge8 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge10 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge9.trans hBridge8
  have hInt11 : (537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12708325655284611062346540421640505085170007315208219939262434080898641518505774475739373159737947154189902353515625 : Int) * (104910188425125913230025 : Int) * (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 : Int) = (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625 : Int) * 537405185647301223046989858964750326491171673614350193634878105423177866671202753634516621596304601325445927312211382355049 * 3516093137634414790507209 := rfl
  have hBridge15 : (q11EdgeS004G005082F02LogP5 * (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625) (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625 : Int) * 1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 = (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625 : Int) * 1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 := rfl
  have hBridge19 : (q11EdgeS004G005082F02LogP5 * (q11EdgeS004G005082F02LogY ^ 2)) = q11EdgeS004G005082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02LogY ^ 2) 5 q11EdgeS004G005082F02LogP5 q11EdgeS004G005082F02LogP6 q11EdgeS004G005082F02LogP5_exact hBridge19
def q11EdgeS004G005082F02LogPositive : QI := ⟨((3426923168983 : Rat) / 1099511627776), ((1713461584769 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082F02LogPositive_exact : logPos q11EdgeS004G005082F02LogArgument q11EdgeS004G005082F02LogK = q11EdgeS004G005082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082F02LogArgument q11EdgeS004G005082F02LogK q11EdgeS004G005082F02LogDown q11EdgeS004G005082F02LogUp q11EdgeS004G005082F02LogY q11EdgeS004G005082F02LogH0 q11EdgeS004G005082F02LogP6 q11EdgeS004G005082F02LogPositive
    q11EdgeS004G005082F02LogDown_exact q11EdgeS004G005082F02LogUp_exact q11EdgeS004G005082F02LogY_exact q11EdgeS004G005082F02LogH0_exact q11EdgeS004G005082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F02LogDown = N3.frac (775613204771) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F02LogUp = N3.frac (193903301193) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G005082F02LogY = N3.frac (-323898423005) (1875124832547) := rfl
  have hBridge7 : q11EdgeS004G005082F02LogH0 = N3.frac (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916) (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591) := rfl
  have hBridge8 : q11EdgeS004G005082F02LogP6 = N3.frac (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625) (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (775613204771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775613204770 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1875124832547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875124832546 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-323898423005 : Int) * 1 < (0 : Int) * 1875124832547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323898423004 rfl
  have hBridge16 : q11EdgeS004G005082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082F02LogY) = N3.frac (323898423005) (1875124832547) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-323898423005) (1875124832547))
  have hInt18 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-323898423005 : Int) * (13933094513179853087942629663428903266796127452307555851980449326697906153813275062891594843762776475254053386951802297304916 : Int) * (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) = (-4512907340398572603122197327897355689051958460643405688702426743008765847255604760104879765164152660655100298767767808039598454033992580 : Int) * 1875124832547 * 13793399764947398058206073046761925046606739622768321636628538039194898577894204009952593287638484767353112134346758813779591 := rfl
  have hBridge22 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0) = N3.frac (-4512907340398572603122197327897355689051958460643405688702426743008765847255604760104879765164152660655100298767767808039598454033992580) (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4512907340398572603122197327897355689051958460643405688702426743008765847255604760104879765164152660655100298767767808039598454033992580 : Int) * (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) = (-9025814680797145206244394655794711378103916921286811377404853486017531694511209520209759530328305321310200597535535616079196908067985160 : Int) * 1 * 25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) = N3.frac (-9025814680797145206244394655794711378103916921286811377404853486017531694511209520209759530328305321310200597535535616079196908067985160) (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3543173414516358781516972841975595891878904617917007142863132315146021574481746687640419966305374486993661697919212516133102219962019767567204052050495750899827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323898423005 : Int) * (1333232839063770289885081438370720235657729122001768915284174760229201317424238514808602862255350205043366579348421987249211126758056640625 : Int) * (3543173414516358781516972841975595891878904617917007142863132315146021574481746687640419966305374486993661697919212516133102219962019767567204052050495750899827 : Int) = (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * 1875124832547 * 1889566685383624531197147637907637785441810387843200863073473202793589655023913173980269416078090269991660118036223857957680638117200539807632048241 := rfl
  have hBridge32 : ((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) = N3.frac (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125) (3543173414516358781516972841975595891878904617917007142863132315146021574481746687640419966305374486993661697919212516133102219962019767567204052050495750899827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1875124832547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-323898423005 : Int) * (-323898423005 : Int) * (3516093137634414790507209 : Int) = (104910188425125913230025 : Int) * 1875124832547 * 1875124832547 := rfl
  have hBridge37 : (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) = N3.frac (104910188425125913230025) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082F02LogY ^ 2) = (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogY) := pow_two q11EdgeS004G005082F02LogY
  have hBridge39 : (q11EdgeS004G005082F02LogY ^ 2) = N3.frac (104910188425125913230025) (3516093137634414790507209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3516093137634414790507209 - (104910188425125913230025 : Int) * 1) * (3516093137634414790507209 : Int) = (3411182949209288877277184 : Int) * 1 * 3516093137634414790507209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2)) = N3.frac (3411182949209288877277184) (3516093137634414790507209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3543173414516358781516972841975595891878904617917007142863132315146021574481746687640419966305374486993661697919212516133102219962019767567204052050495750899827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3516093137634414790507209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3437455227884393354942981289022589383674755765025987551461129103211984097598378315803543850179897810075467828626453817459991363866990716216209922503649632714752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3411182949209288877277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * 3516093137634414790507209 * (3437455227884393354942981289022589383674755765025987551461129103211984097598378315803543850179897810075467828626453817459991363866990716216209922503649632714752 : Int) = (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * 3543173414516358781516972841975595891878904617917007142863132315146021574481746687640419966305374486993661697919212516133102219962019767567204052050495750899827 * (3411182949209288877277184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))) = N3.frac (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125) (3437455227884393354942981289022589383674755765025987551461129103211984097598378315803543850179897810075467828626453817459991363866990716216209922503649632714752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3437455227884393354942981289022589383674755765025987551461129103211984097598378315803543850179897810075467828626453817459991363866990716216209922503649632714752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * (1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 : Int) = (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * 1 * 3437455227884393354942981289022589383674755765025987551461129103211984097598378315803543850179897810075467828626453817459991363866990716216209922503649632714752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2)))) = N3.frac (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125) (1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G005082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G005082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((193903301193 : Int) * 1099511627776 - (775613204771 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082F02LogUp - q11EdgeS004G005082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (775613204771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (775613204771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (775613204771 : Int) = (1 : Int) * 1099511627776 * (775613204771 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082F02LogUp - q11EdgeS004G005082F02LogDown) / q11EdgeS004G005082F02LogDown) = N3.frac (1) (775613204771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9025814680797145206244394655794711378103916921286811377404853486017531694511209520209759530328305321310200597535535616079196908067985160 : Int) * 1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 - (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * 25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277) * (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) = (-46183057746038218198195920296562730912351194819670351054152002943051064537856466214002871164511667040338866614512568440459613200394712563420625928254197431399785 : Int) * 25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 * 1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) = N3.frac (-46183057746038218198195920296562730912351194819670351054152002943051064537856466214002871164511667040338866614512568440459613200394712563420625928254197431399785) (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-46183057746038218198195920296562730912351194819670351054152002943051064537856466214002871164511667040338866614512568440459613200394712563420625928254197431399785 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952) * (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 : Int) = (39337106147715163746152161022337594587508172088626372341220690954949278792420288614089910427781531823016138683040366040264652280906889258377349736088043651130942085700434804967 : Int) * 132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogK : Rat) * L2.lo)) = N3.frac (39337106147715163746152161022337594587508172088626372341220690954949278792420288614089910427781531823016138683040366040264652280906889258377349736088043651130942085700434804967) (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9025814680797145206244394655794711378103916921286811377404853486017531694511209520209759530328305321310200597535535616079196908067985160 : Int) * 1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 + (431832014071234157523349580564273380895580431555836200480973646271062299064379283509489806491837169037549832687075082105287701887233704076905517578125 : Int) * 25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277) * (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) = (-46183057679536088031225860037966895505453094161750964594553228068981123012112872158088461504050236840595942582729894206650050556180406472786635500410747724368535 : Int) * 25864346424500818944157015681027904803593827805705079057459324372386753918570517730044212409891509954455814643336279887920651930041148277 * 1718727613942196677471490644511294691837377882512993775730564551605992048799189157901771925089948905037733914313226908729995681933495358108104961251824816357376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) = N3.frac (-46183057679536088031225860037966895505453094161750964594553228068981123012112872158088461504050236840595942582729894206650050556180406472786635500410747724368535) (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775613204771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-46183057679536088031225860037966895505453094161750964594553228068981123012112872158088461504050236840595942582729894206650050556180406472786635500410747724368535 : Int) * 775613204771 + (1 : Int) * 132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952) * (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) = (-46183057679365459133394468472413684677719630068882095279440843418577975794659319261765092205023812957432456299728376884353473696354862671725475546310521037916823 : Int) * 132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 * 775613204771 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogUp - q11EdgeS004G005082F02LogDown) / q11EdgeS004G005082F02LogDown)) = N3.frac (-46183057679365459133394468472413684677719630068882095279440843418577975794659319261765092205023812957432456299728376884353473696354862671725475546310521037916823) (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-46183057679365459133394468472413684677719630068882095279440843418577975794659319261765092205023812957432456299728376884353473696354862671725475546310521037916823 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952) * (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 : Int) = (39337106154073573538619579879484505441414621277709958483862573852253870099760282501476812845753671363564329038908116387835612045487658058307559727494300527728783578361143475993 : Int) * 132342026273549144165304779627369691271478096953500520731253470473661387757537565158436438231926065687905511402118471972209667508879142574324082016390510859517952 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogUp - q11EdgeS004G005082F02LogDown) / q11EdgeS004G005082F02LogDown)) + ((q11EdgeS004G005082F02LogK : Rat) * L2.hi)) = N3.frac (39337106154073573538619579879484505441414621277709958483862573852253870099760282501476812845753671363564329038908116387835612045487658058307559727494300527728783578361143475993) (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3426923168983 : Int) * 12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 ≤ (39337106147715163746152161022337594587508172088626372341220690954949278792420288614089910427781531823016138683040366040264652280906889258377349736088043651130942085700434804967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4547791287042758326232595967113157097652293249030216481690127200513585939707040612906582765636161009484966079210390438281505560160985938711847995768442407269565520231259963392 rfl
  have hInt115 : (39337106147715163746152161022337594587508172088626372341220690954949278792420288614089910427781531823016138683040366040264652280906889258377349736088043651130942085700434804967 : Int) * 1099511627776 < ((3426923168983 : Int)+1) * 12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8073327856781737386553580678868602094955404900984710498448028781853108296813494394421111004956153299435466145265324433335779930721805825959866979244385547930434479768740036607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogK : Rat) * L2.lo))) = N3.frac (3426923168983) 1099511627776 := root129_rdn_cert (3426923168983 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3426923169538 : Int)-1) * 12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 < (39337106154073573538619579879484505441414621277709958483862573852253870099760282501476812845753671363564329038908116387835612045487658058307559727494300527728783578361143475993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593286590982184509488298241860640706516527560454258934097944181181554693993759240381697103047567418820411360600089983108197047873611159174221537948015749878913677746207981567 rfl
  have hInt119 : (39337106154073573538619579879484505441414621277709958483862573852253870099760282501476812845753671363564329038908116387835612045487658058307559727494300527728783578361143475993 : Int) * 1099511627776 ≤ (3426923169538 : Int) * 12621119143824495712786176645981759192607698150014926980138155982366694236520535007327693770592314308920432224475714871617285490882791764671714975012827955200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9027832552842311203297878404121118486091170589560668046040211801185139542526775766945996667544746890100020863875624888509088443009180605497493437064812205321086322253792018432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogUp - q11EdgeS004G005082F02LogDown) / q11EdgeS004G005082F02LogDown)) + ((q11EdgeS004G005082F02LogK : Rat) * L2.hi))) = N3.frac (3426923169538) 1099511627776 := root129_rup_cert (3426923169538 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082F02LogPositive.lo = N3.frac (3426923168983) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082F02LogPositive.hi = N3.frac (1713461584769) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3426923168983 : Int) * 1099511627776 = (3426923168983 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogK : Rat) * L2.lo))) = q11EdgeS004G005082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3426923169538 : Int) * 549755813888 = (1713461584769 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082F02LogY * q11EdgeS004G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F02LogY) * q11EdgeS004G005082F02LogP6) / ((1 : Rat) - (q11EdgeS004G005082F02LogY ^ 2))))) + ((q11EdgeS004G005082F02LogUp - q11EdgeS004G005082F02LogDown) / q11EdgeS004G005082F02LogDown)) + ((q11EdgeS004G005082F02LogK : Rat) * L2.hi))) = q11EdgeS004G005082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082F02LogValue : QI := ⟨((3426923168983 : Rat) / 1099511627776), ((1713461584769 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082F02LogValue_exact : logI q11EdgeS004G005082F02LogArgument = q11EdgeS004G005082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082F02LogArgument q11EdgeS004G005082F02LogK q11EdgeS004G005082F02LogPositive q11EdgeS004G005082F02LogValue q11EdgeS004G005082F02LogK_exact q11EdgeS004G005082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F02LogArgument = N3.frac (1057437805052887855800676356640525034102681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (1057437805052887855800676356640525034102681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057437805052887855800676356640525034102680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F02LogPositive.lo = N3.frac (3426923168983) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082F02LogPositive.hi = N3.frac (1713461584769) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G005082F02LogValue.lo = N3.frac (3426923168983) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082F02LogValue.hi = N3.frac (1713461584769) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3426923168983 : Int) * 1099511627776 = (3426923168983 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082F02LogPositive.lo = q11EdgeS004G005082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1713461584769 : Int) * 549755813888 = (1713461584769 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G005082F02LogPositive.hi = q11EdgeS004G005082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082F02AtanMagnitude : Rat := ((1019901599058875200709 : Rat) / 131295595090000000000)
def q11EdgeS004G005082F02AtanReduced : Rat := ((131295595090000000000 : Rat) / 1019901599058875200709)
def q11EdgeS004G005082F02AtanRatio : Rat := ((-494719218698875200709 : Rat) / 4210901991325500802836)
def q11EdgeS004G005082F02AtanDown : Rat := ((-129176488687 : Rat) / 1099511627776)
def q11EdgeS004G005082F02AtanUp : Rat := ((-64588244343 : Rat) / 549755813888)
def q11EdgeS004G005082F02AtanIndex : Nat := 1
theorem q11EdgeS004G005082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082F02AtanArgument = q11EdgeS004G005082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082F02AtanArgument = N3.frac (1019901599058875200709) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (1019901599058875200709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019901599058875200709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082F02AtanMagnitude = N3.frac (1019901599058875200709) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1019901599058875200709 : Int) * 131295595090000000000 = (1019901599058875200709 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082F02AtanArgument = q11EdgeS004G005082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082F02AtanMagnitude = q11EdgeS004G005082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G005082F02AtanMagnitude = N3.frac (1019901599058875200709) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (1019901599058875200709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888606003968875200708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (1019901599058875200709 : Int) = (131295595090000000000 : Int) * 1 * (1019901599058875200709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082F02AtanMagnitude) = N3.frac (131295595090000000000) (1019901599058875200709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082F02AtanReduced = N3.frac (131295595090000000000) (1019901599058875200709) := rfl
  have hInt14 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 1019901599058875200709 = (131295595090000000000 : Int) * 1019901599058875200709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082F02AtanMagnitude) = q11EdgeS004G005082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082F02AtanIndex_exact : atIdx q11EdgeS004G005082F02AtanReduced = q11EdgeS004G005082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G005082F02AtanReduced = N3.frac (131295595090000000000) (1019901599058875200709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1019901599058875200709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019901599058875200708 rfl
  have hInt12 : (1 : Int) * 1019901599058875200709 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30463161661124799291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1019901599058875200709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019901599058875200708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131295595090000000000 : Int) * 8 < (3 : Int) * 1019901599058875200709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2009340036456625602126 rfl
  have hBridge25 : q11EdgeS004G005082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082F02AtanIndex]
theorem q11EdgeS004G005082F02AtanRatio_exact : (q11EdgeS004G005082F02AtanReduced - (q11EdgeS004G005082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082F02AtanReduced * ((q11EdgeS004G005082F02AtanIndex : Rat) / 4)) = q11EdgeS004G005082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G005082F02AtanReduced = N3.frac (131295595090000000000) (1019901599058875200709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4079606396235500802836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (1 : Int) * 1019901599058875200709) * (4079606396235500802836 : Int) = (-494719218698875200709 : Int) * 1019901599058875200709 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082F02AtanReduced - ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-494719218698875200709) (4079606396235500802836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (1019901599058875200709 : Int) = (32823898772500000000 : Int) * 1019901599058875200709 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082F02AtanReduced * ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (1019901599058875200709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1019901599058875200709 + (32823898772500000000 : Int) * 1) * (1019901599058875200709 : Int) = (1052725497831375200709 : Int) * 1 * 1019901599058875200709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082F02AtanReduced * ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1052725497831375200709) (1019901599058875200709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4079606396235500802836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1019901599058875200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4210901991325500802836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1052725497831375200709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-494719218698875200709 : Int) * 1019901599058875200709 * (4210901991325500802836 : Int) = (-494719218698875200709 : Int) * 4079606396235500802836 * (1052725497831375200709 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F02AtanReduced - ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F02AtanReduced * ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-494719218698875200709) (4210901991325500802836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082F02AtanRatio = N3.frac (-494719218698875200709) (4210901991325500802836) := rfl
  have hInt35 : (4210901991325500802836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4210901991325500802836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-494719218698875200709 : Int) * 4210901991325500802836 = (-494719218698875200709 : Int) * 4210901991325500802836 := rfl
  have hBridge38 : ((q11EdgeS004G005082F02AtanReduced - ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F02AtanReduced * ((q11EdgeS004G005082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082F02AtanDown_exact : rdn q11EdgeS004G005082F02AtanRatio = q11EdgeS004G005082F02AtanDown := by
  have hBridge1 : q11EdgeS004G005082F02AtanRatio = N3.frac (-494719218698875200709) (4210901991325500802836) := rfl
  have hInt2 : 0 < (4210901991325500802836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-129176488687 : Int) * 4210901991325500802836 ≤ (-494719218698875200709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853117880322672223148 rfl
  have hInt4 : (-494719218698875200709 : Int) * 1099511627776 < ((-129176488687 : Int)+1) * 4210901991325500802836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3357784111002828579687 rfl
  have hBridge5 : (rdn q11EdgeS004G005082F02AtanRatio) = N3.frac (-129176488687) 1099511627776 := root129_rdn_cert (-129176488687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129176488687 : Int) * 1099511627776 = (-129176488687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082F02AtanRatio) = q11EdgeS004G005082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082F02AtanUp_exact : rup q11EdgeS004G005082F02AtanRatio = q11EdgeS004G005082F02AtanUp := by
  have hBridge1 : q11EdgeS004G005082F02AtanRatio = N3.frac (-494719218698875200709) (4210901991325500802836) := rfl
  have hInt2 : 0 < (4210901991325500802836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-129176488686 : Int)-1) * 4210901991325500802836 < (-494719218698875200709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853117880322672223147 rfl
  have hInt4 : (-494719218698875200709 : Int) * 1099511627776 ≤ (-129176488686 : Int) * 4210901991325500802836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3357784111002828579688 rfl
  have hBridge5 : (rup q11EdgeS004G005082F02AtanRatio) = N3.frac (-129176488686) 1099511627776 := root129_rup_cert (-129176488686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F02AtanUp = N3.frac (-64588244343) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129176488686 : Int) * 549755813888 = (-64588244343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082F02AtanRatio) = q11EdgeS004G005082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082F02AtanH0 : Rat := ((8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G005082F02AtanH1 : Rat := ((2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G005082F02AtanH2 : Rat := ((1212481365139976458880836534764650934498242256722969878201259593634034543013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G005082F02AtanH3 : Rat := ((143152896802595903331943325268612693671417882785279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G005082F02AtanH4 : Rat := ((13148004928695397170912215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F02AtanP1 : Rat := ((16686565229502638983969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082F02AtanP2 : Rat := ((278441459158446458826526653576007388638992961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082F02AtanP3 : Rat := ((4646231570845311813639147138252184749089251570939493404652382842209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082F02AtanP4 : Rat := ((77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082F02AtanP5 : Rat := ((1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082F02AtanP6 : Rat := ((21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082F02AtanH6_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 6 0 = q11EdgeS004G005082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082F02AtanH5_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 5 1 = q11EdgeS004G005082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16686565229502638983969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH6)) = q11EdgeS004G005082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F02AtanDown ^ 2) 5 0 q11EdgeS004G005082F02AtanH6 q11EdgeS004G005082F02AtanH5 q11EdgeS004G005082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35dacb2a747a6174 : q11EdgeS004G005082F02AtanH4 = N3.frac (13148004928695397170912215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanH4_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 4 2 = q11EdgeS004G005082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH4 = N3.frac (13148004928695397170912215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35dacb2a747a6174
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16686565229502638983969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16686565229502638983969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH5) = N3.frac (-16686565229502638983969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16686565229502638983969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13148004928695397170912215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH5)) = N3.frac (13148004928695397170912215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13148004928695397170912215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13148004928695397170912215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH5)) = q11EdgeS004G005082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F02AtanDown ^ 2) 4 1 q11EdgeS004G005082F02AtanH5 q11EdgeS004G005082F02AtanH4 q11EdgeS004G005082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c9fc78758116680 : q11EdgeS004G005082F02AtanH3 = N3.frac (143152896802595903331943325268612693671417882785279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanH3_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 3 3 = q11EdgeS004G005082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH3 = N3.frac (143152896802595903331943325268612693671417882785279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c9fc78758116680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F02AtanH4 = N3.frac (13148004928695397170912215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35dacb2a747a6174
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16686565229502638983969 : Int) * (13148004928695397170912215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-219395041880497938603067595757046467788491281335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH4) = N3.frac (-219395041880497938603067595757046467788491281335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-219395041880497938603067595757046467788491281335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143152896802595903331943325268612693671417882785279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH4)) = N3.frac (143152896802595903331943325268612693671417882785279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143152896802595903331943325268612693671417882785279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143152896802595903331943325268612693671417882785279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH4)) = q11EdgeS004G005082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F02AtanDown ^ 2) 3 2 q11EdgeS004G005082F02AtanH4 q11EdgeS004G005082F02AtanH3 q11EdgeS004G005082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8858f55ced499b0 : q11EdgeS004G005082F02AtanH2 = N3.frac (1212481365139976458880836534764650934498242256722969878201259593634034543013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanH2_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 2 4 = q11EdgeS004G005082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH2 = N3.frac (1212481365139976458880836534764650934498242256722969878201259593634034543013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8858f55ced499b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F02AtanH3 = N3.frac (143152896802595903331943325268612693671417882785279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c9fc78758116680
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16686565229502638983969 : Int) * (143152896802595903331943325268612693671417882785279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2388730150288776304077726650038319394040816762366811955402700772350192351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH3) = N3.frac (-2388730150288776304077726650038319394040816762366811955402700772350192351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2388730150288776304077726650038319394040816762366811955402700772350192351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212481365139976458880836534764650934498242256722969878201259593634034543013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH3)) = N3.frac (1212481365139976458880836534764650934498242256722969878201259593634034543013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212481365139976458880836534764650934498242256722969878201259593634034543013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212481365139976458880836534764650934498242256722969878201259593634034543013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH3)) = q11EdgeS004G005082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F02AtanDown ^ 2) 2 3 q11EdgeS004G005082F02AtanH3 q11EdgeS004G005082F02AtanH2 q11EdgeS004G005082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a80cc5e1b2c6f853 : q11EdgeS004G005082F02AtanH1 = N3.frac (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanH1_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 1 5 = q11EdgeS004G005082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH1 = N3.frac (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a80cc5e1b2c6f853
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F02AtanH2 = N3.frac (1212481365139976458880836534764650934498242256722969878201259593634034543013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8858f55ced499b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16686565229502638983969 : Int) * (1212481365139976458880836534764650934498242256722969878201259593634034543013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20232149388964624298094819038193116164599604694905143513943158638219623359865855638095303547958597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH2) = N3.frac (-20232149388964624298094819038193116164599604694905143513943158638219623359865855638095303547958597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20232149388964624298094819038193116164599604694905143513943158638219623359865855638095303547958597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH2)) = N3.frac (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH2)) = q11EdgeS004G005082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F02AtanDown ^ 2) 1 4 q11EdgeS004G005082F02AtanH2 q11EdgeS004G005082F02AtanH1 q11EdgeS004G005082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_867ae760d9a24ada : q11EdgeS004G005082F02AtanH0 = N3.frac (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanH0_exact : hsum (-q11EdgeS004G005082F02AtanDown ^ 2) 0 6 = q11EdgeS004G005082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge8 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (-16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F02AtanH0 = N3.frac (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_867ae760d9a24ada
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F02AtanH1 = N3.frac (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a80cc5e1b2c6f853
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16686565229502638983969 : Int) * (2446832877099686520868155251587639576201524118627028805774889898396444159916773979638425906863786683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40829236409415533057205873794893627669894010985427557925400610166081434074370186557389522758491730395637546568623072684827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH1) = N3.frac (-40829236409415533057205873794893627669894010985427557925400610166081434074370186557389522758491730395637546568623072684827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40829236409415533057205873794893627669894010985427557925400610166081434074370186557389522758491730395637546568623072684827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH1)) = N3.frac (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F02AtanDown ^ 2)) * q11EdgeS004G005082F02AtanH1)) = q11EdgeS004G005082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F02AtanDown ^ 2) 0 5 q11EdgeS004G005082F02AtanH1 q11EdgeS004G005082F02AtanH0 q11EdgeS004G005082F02AtanH1_exact hBridge33
theorem q11EdgeS004G005082F02AtanP0_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8a76c1afe9534d8 : q11EdgeS004G005082F02AtanP1 = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanP1_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP1 = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8a76c1afe9534d8
  have hBridge2 : q11EdgeS004G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge10 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16686565229502638983969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02AtanP0 * (q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16686565229502638983969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16686565229502638983969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F02AtanP0 * (q11EdgeS004G005082F02AtanDown ^ 2)) = q11EdgeS004G005082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02AtanDown ^ 2) 0 q11EdgeS004G005082F02AtanP0 q11EdgeS004G005082F02AtanP1 q11EdgeS004G005082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f31eaa1f9d46392 : q11EdgeS004G005082F02AtanP2 = N3.frac (278441459158446458826526653576007388638992961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanP2_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP2 = N3.frac (278441459158446458826526653576007388638992961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f31eaa1f9d46392
  have hBridge2 : q11EdgeS004G005082F02AtanP1 = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8a76c1afe9534d8
  have hBridge3 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge10 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16686565229502638983969 : Int) * (16686565229502638983969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (278441459158446458826526653576007388638992961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02AtanP1 * (q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (278441459158446458826526653576007388638992961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278441459158446458826526653576007388638992961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (278441459158446458826526653576007388638992961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F02AtanP1 * (q11EdgeS004G005082F02AtanDown ^ 2)) = q11EdgeS004G005082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02AtanDown ^ 2) 1 q11EdgeS004G005082F02AtanP1 q11EdgeS004G005082F02AtanP2 q11EdgeS004G005082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c38f7fce815f42b8 : q11EdgeS004G005082F02AtanP3 = N3.frac (4646231570845311813639147138252184749089251570939493404652382842209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanP3_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP3 = N3.frac (4646231570845311813639147138252184749089251570939493404652382842209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c38f7fce815f42b8
  have hBridge2 : q11EdgeS004G005082F02AtanP2 = N3.frac (278441459158446458826526653576007388638992961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f31eaa1f9d46392
  have hBridge3 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge10 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278441459158446458826526653576007388638992961 : Int) * (16686565229502638983969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4646231570845311813639147138252184749089251570939493404652382842209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02AtanP2 * (q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (4646231570845311813639147138252184749089251570939493404652382842209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4646231570845311813639147138252184749089251570939493404652382842209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4646231570845311813639147138252184749089251570939493404652382842209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F02AtanP2 * (q11EdgeS004G005082F02AtanDown ^ 2)) = q11EdgeS004G005082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02AtanDown ^ 2) 2 q11EdgeS004G005082F02AtanP2 q11EdgeS004G005082F02AtanP3 q11EdgeS004G005082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e7d1fe65563f851 : q11EdgeS004G005082F02AtanP4 = N3.frac (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanP4_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP4 = N3.frac (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e7d1fe65563f851
  have hBridge2 : q11EdgeS004G005082F02AtanP3 = N3.frac (4646231570845311813639147138252184749089251570939493404652382842209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c38f7fce815f42b8
  have hBridge3 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge10 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4646231570845311813639147138252184749089251570939493404652382842209 : Int) * (16686565229502638983969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02AtanP3 * (q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F02AtanP3 * (q11EdgeS004G005082F02AtanDown ^ 2)) = q11EdgeS004G005082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02AtanDown ^ 2) 3 q11EdgeS004G005082F02AtanP3 q11EdgeS004G005082F02AtanP4 q11EdgeS004G005082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_976592005beab33f : q11EdgeS004G005082F02AtanP5 = N3.frac (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanP5_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP5 = N3.frac (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_976592005beab33f
  have hBridge2 : q11EdgeS004G005082F02AtanP4 = N3.frac (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e7d1fe65563f851
  have hBridge3 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge10 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77529646178284807363188298962848335461411566798049276116662942458490943240303740207547521 : Int) * (16686565229502638983969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02AtanP4 * (q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F02AtanP4 * (q11EdgeS004G005082F02AtanDown ^ 2)) = q11EdgeS004G005082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02AtanDown ^ 2) 4 q11EdgeS004G005082F02AtanP4 q11EdgeS004G005082F02AtanP5 q11EdgeS004G005082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2c2e926dced89f3 : q11EdgeS004G005082F02AtanP6 = N3.frac (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanP6_exact : (q11EdgeS004G005082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G005082F02AtanP6 = N3.frac (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b2c2e926dced89f3
  have hBridge2 : q11EdgeS004G005082F02AtanP5 = N3.frac (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_976592005beab33f
  have hBridge3 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129176488687 : Int) * (-129176488687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16686565229502638983969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F02AtanDown ^ 2) = (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanDown) := pow_two q11EdgeS004G005082F02AtanDown
  have hBridge10 : (q11EdgeS004G005082F02AtanDown ^ 2) = N3.frac (16686565229502638983969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1293703498174209423988070183457263653874033425605306698618843865899158148593234781413206427872619528140724690849 : Int) * (16686565229502638983969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F02AtanP5 * (q11EdgeS004G005082F02AtanDown ^ 2)) = N3.frac (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F02AtanP5 * (q11EdgeS004G005082F02AtanDown ^ 2)) = q11EdgeS004G005082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F02AtanDown ^ 2) 5 q11EdgeS004G005082F02AtanP5 q11EdgeS004G005082F02AtanP6 q11EdgeS004G005082F02AtanP5_exact hBridge19
def q11EdgeS004G005082F02AtanSeries : QI := ⟨((-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983 : Rat) / (45045 * 2 ^ 520)), ((-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G005082F02AtanShifted : QI := ⟨((1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082F02AtanPositive : QI := ⟨((21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082F02AtanValue : QI := ⟨((396584741927 : Rat) / 274877906944), ((793169483855 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_52eb6da735da1a40 : q11EdgeS004G005082F02AtanSeries.lo = N3.frac (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f3e3d8e947405f2 : q11EdgeS004G005082F02AtanSeries.hi = N3.frac (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanSeries_exact : atser q11EdgeS004G005082F02AtanRatio = q11EdgeS004G005082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082F02AtanRatio q11EdgeS004G005082F02AtanDown q11EdgeS004G005082F02AtanUp q11EdgeS004G005082F02AtanH0 q11EdgeS004G005082F02AtanP6 q11EdgeS004G005082F02AtanSeries
    q11EdgeS004G005082F02AtanDown_exact q11EdgeS004G005082F02AtanUp_exact q11EdgeS004G005082F02AtanH0_exact q11EdgeS004G005082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F02AtanDown = N3.frac (-129176488687) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F02AtanUp = N3.frac (-64588244343) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082F02AtanH0 = N3.frac (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_867ae760d9a24ada
  have hBridge7 : q11EdgeS004G005082F02AtanP6 = N3.frac (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b2c2e926dced89f3
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-129176488687 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129176488686 rfl
  have hBridge11 : q11EdgeS004G005082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-129176488687 : Int) * (8906666591161722730100554057195542516882536561167831914032834060247262576213984552834331626357185855529766944316946991863013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1150531916152083130432264975541751948878904490601560322751379945530078790599024250880396793117335329687997356074304662036771179848233931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanH0) = N3.frac (-1150531916152083130432264975541751948878904490601560322751379945530078790599024250880396793117335329687997356074304662036771179848233931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082F02AtanDown) = N3.frac (129176488687) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-129176488687) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (129176488687 : Int) * (21587467809919693770762876105522815027209959740405465686812178284701236559040887706584376517935155344283757006961859951680692991999681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) = N3.frac (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) / (13 : Rat)) = N3.frac (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1150531916152083130432264975541751948878904490601560322751379945530078790599024250880396793117335329687997356074304662036771179848233931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanH0) - (((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) / (13 : Rat))) = N3.frac (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1150531916152083130432264975541751948878904490601560322751379945530078790599024250880396793117335329687997356074304662036771179848233931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2788593291329067988757455036604650533582780961580212095085460033287536349543856038400034088679999046930458327127665682288759404917366974204108847 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18081800616440647342696083464330611824283150151370179895502518451387885299645317744063417760173837017675520838474435535131190839364755918155756764341905462797273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanH0) + (((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) / (13 : Rat))) = N3.frac (-18081800616440647342696083464330611824283150151370179895502518451387885299645317744063417760173837017675520838474435535131190839364755918155756764341905462797273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64588244343 : Int) * 1099511627776 - (-129176488687 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G005082F02AtanUp - q11EdgeS004G005082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18081800616440647342696083464330611824283150151370179895502518451387885299645317744063417760173837017675520838474435535131190839364755918155756764341905462797273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanH0) + (((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F02AtanUp - q11EdgeS004G005082F02AtanDown)) = N3.frac (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082F02AtanSeries.lo = N3.frac (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52eb6da735da1a40
  have hBridge53 : q11EdgeS004G005082F02AtanSeries.hi = N3.frac (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f3e3d8e947405f2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanH0) - (((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) / (13 : Rat))) = q11EdgeS004G005082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082F02AtanDown * q11EdgeS004G005082F02AtanH0) + (((-q11EdgeS004G005082F02AtanDown) * q11EdgeS004G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F02AtanUp - q11EdgeS004G005082F02AtanDown)) = q11EdgeS004G005082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_08ffde8c1275d7f8 : q11EdgeS004G005082F02AtanShifted.lo = N3.frac (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31e292492e1841b1 : q11EdgeS004G005082F02AtanShifted.hi = N3.frac (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanShifted_exact : atanS q11EdgeS004G005082F02AtanReduced = q11EdgeS004G005082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082F02AtanReduced q11EdgeS004G005082F02AtanRatio q11EdgeS004G005082F02AtanIndex q11EdgeS004G005082F02AtanSeries q11EdgeS004G005082F02AtanShifted
    q11EdgeS004G005082F02AtanIndex_exact q11EdgeS004G005082F02AtanRatio_exact q11EdgeS004G005082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082F02AtanSeries.lo = N3.frac (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52eb6da735da1a40
  have hBridge9 : q11EdgeS004G005082F02AtanSeries.hi = N3.frac (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f3e3d8e947405f2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18081800616459972294204993905492700987686820379567908567566269321206827537676000370965756682519949253910073231869663611338185562543017020831834117473139937106983 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082F02AtanSeries.lo) = N3.frac (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18081800616300028179247099594268027777067116975127734292166174825897434574398992874088281417815517829263025842633541131018827078036430464091283223530283621819353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082F02AtanSeries.hi) = N3.frac (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082F02AtanShifted.lo = N3.frac (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ffde8c1275d7f8
  have hBridge21 : q11EdgeS004G005082F02AtanShifted.hi = N3.frac (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31e292492e1841b1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082F02AtanSeries.lo) = q11EdgeS004G005082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082F02AtanSeries.hi) = q11EdgeS004G005082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa04c1cd4b74f654 : q11EdgeS004G005082F02AtanPositive.lo = N3.frac (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7db4aff09d54d621 : q11EdgeS004G005082F02AtanPositive.hi = N3.frac (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F02AtanPositive_exact : atanP q11EdgeS004G005082F02AtanMagnitude = q11EdgeS004G005082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082F02AtanMagnitude q11EdgeS004G005082F02AtanReduced q11EdgeS004G005082F02AtanShifted q11EdgeS004G005082F02AtanPositive
    q11EdgeS004G005082F02AtanReduced_exact q11EdgeS004G005082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F02AtanMagnitude = N3.frac (1019901599058875200709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (1019901599058875200709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888606003968875200708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082F02AtanShifted.lo = N3.frac (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ffde8c1275d7f8
  have hBridge24 : q11EdgeS004G005082F02AtanShifted.hi = N3.frac (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31e292492e1841b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1887792562198096042707606370661551136495812101231801616692449784265146938842679218382737441459706696060425093207200327525080553454659723615563414527383957086645521050311441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F02AtanShifted.hi) = N3.frac (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1887792562182842583228549142399102203349233968036420868623449901719261075019438833003281106639857792259946340284215469894511973127319043303327291071162991557378458185590784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F02AtanShifted.lo) = N3.frac (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082F02AtanPositive.lo = N3.frac (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa04c1cd4b74f654
  have hBridge46 : q11EdgeS004G005082F02AtanPositive.hi = N3.frac (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7db4aff09d54d621
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F02AtanShifted.hi) = q11EdgeS004G005082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F02AtanShifted.lo) = q11EdgeS004G005082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082F02AtanValue_exact : atanI q11EdgeS004G005082F02AtanArgument = q11EdgeS004G005082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082F02AtanArgument q11EdgeS004G005082F02AtanMagnitude q11EdgeS004G005082F02AtanPositive q11EdgeS004G005082F02AtanValue
    q11EdgeS004G005082F02AtanMagnitude_exact q11EdgeS004G005082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F02AtanArgument = N3.frac (1019901599058875200709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (1019901599058875200709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019901599058875200709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F02AtanPositive.lo = N3.frac (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa04c1cd4b74f654
  have hBridge10 : q11EdgeS004G005082F02AtanPositive.hi = N3.frac (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7db4aff09d54d621
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1586338967708 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 423139321237956348033264421537473571992321256389236330817297114428205606613271786015394992718184561874931184275268379237738416603137296844593701455322742472957197164899991552 rfl
  have hInt13 : (21273580416262400887265362257203847320433620712700124941195332542407470215342022434225868506240180655426251732790652766885148662005072371791540357451230987056839398681834570377 : Int) * 1099511627776 < ((1586338967708 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14321848672030214705441148567822446809167542840011749013410188853160829079291584746456295138163850714011237884377325960623280715507803456164124651071021449527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G005082F02AtanPositive.lo) = N3.frac (1586338967708) 1099511627776 := root129_rdn_cert (1586338967708 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1586338967710 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2449507470064684073342182477726560856338904846541083286533522186247491695536090909769509241278250722662266357736023219287261100232139113441380523348347635613317128443444330495 rfl
  have hInt17 : (21273580416277654346818144425432637108847570910842305291170131745435361005886400249443270014489553841889088936368047800895148087675676023803081576568006656351150053309186948471 : Int) * 1099511627776 ≤ (1586338967710 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12295480523203486980132230511633359524820959249859902057693963781341542990368765622702180889603784553223902710916571120573758031878801639567337829177996556386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G005082F02AtanPositive.hi) = N3.frac (1586338967710) 1099511627776 := root129_rup_cert (1586338967710 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082F02AtanValue.lo = N3.frac (396584741927) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G005082F02AtanValue.hi = N3.frac (793169483855) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586338967708 : Int) * 274877906944 = (396584741927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082F02AtanPositive.lo) = q11EdgeS004G005082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586338967710 : Int) * 549755813888 = (793169483855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082F02AtanPositive.hi) = q11EdgeS004G005082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082F02 : EV := ⟨⟨((3855400172341 : Rat) / 1099511627776), ((3855400173651 : Rat) / 1099511627776)⟩, ⟨((3426923168983 : Rat) / 2199023255552), ((1713461584769 : Rat) / 1099511627776)⟩, ⟨((396584741927 : Rat) / 274877906944), ((793169483855 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G005082F02AtU_exact : edge q11EdgeS004G005082F02U q11EdgeS004G005082Y = q11EdgeS004G005082F02 := by
  refine q11Edge082_exact q11EdgeS004G005082F02U q11EdgeS004G005082Y q11EdgeS004G005082F02LogArgument q11EdgeS004G005082F02AtanArgument q11EdgeS004G005082F02LogValue q11EdgeS004G005082F02AtanValue q11EdgeS004G005082F02
    q11EdgeS004G005082F02LogArgument_exact q11EdgeS004G005082F02AtanArgument_exact q11EdgeS004G005082F02LogValue_exact q11EdgeS004G005082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F02U = N3.frac (1019901599058875200709) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (1019901599058875200709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019901599058875200709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082F02LogValue.lo = N3.frac (3426923168983) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082F02LogValue.hi = N3.frac (1713461584769) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3426923168983 : Int) * (2199023255552 : Int) = (3426923168983 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) = N3.frac (3426923168983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1713461584769 : Int) * (1099511627776 : Int) = (1713461584769 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) = N3.frac (1713461584769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082F02AtanValue.lo = N3.frac (396584741927) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G005082F02AtanValue.hi = N3.frac (793169483855) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3426923168983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1227899913431 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) - (1 : Rat)) = N3.frac (1227899913431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1019901599058875200709 : Int) * (1227899913431 : Int) * (475948065229504520887897948160000 : Int) = (1252337085192531330022813849822579 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) - (1 : Rat))) = N3.frac (1252337085192531330022813849822579) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (396584741927 : Int) * (92958606490137601735917568 : Int) = (81359108898311778653796875 : Int) * 43287224364531041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.lo) = N3.frac (81359108898311778653796875) (92958606490137601735917568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (92958606490137601735917568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1252337085192531330022813849822579 : Int) * 92958606490137601735917568 + (81359108898311778653796875 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (1668895722751887636730253849822579 : Int) * 475948065229504520887897948160000 * 92958606490137601735917568 := rfl
  have hBridge57 : ((q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.lo)) = N3.frac (1668895722751887636730253849822579) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1713461584769 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (613949956993 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) - (1 : Rat)) = N3.frac (613949956993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1019901599058875200709 : Int) * (613949956993 : Int) * (237974032614752260443948974080000 : Int) = (626168542879288358750244793108037 : Int) * 216436121822655205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) - (1 : Rat))) = N3.frac (626168542879288358750244793108037) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (793169483855 : Int) * (185917212980275203471835136 : Int) = (162718217796828706674921875 : Int) * 43287224364531041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.hi) = N3.frac (162718217796828706674921875) (185917212980275203471835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((626168542879288358750244793108037 : Int) * 185917212980275203471835136 + (162718217796828706674921875 : Int) * 237974032614752260443948974080000) * (237974032614752260443948974080000 : Int) = (834447861659229103294144793108037 : Int) * 237974032614752260443948974080000 * 185917212980275203471835136 := rfl
  have hBridge77 : ((q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.hi)) = N3.frac (834447861659229103294144793108037) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3855400172341 : Int) * 475948065229504520887897948160000 ≤ (1668895722751887636730253849822579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134734088690792966830201245794304 rfl
  have hInt80 : (1668895722751887636730253849822579 : Int) * 1099511627776 < ((3855400172341 : Int)+1) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341213976538711554057696702365695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.lo))) = N3.frac (3855400172341) 1099511627776 := root129_rdn_cert (3855400172341 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (237974032614752260443948974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3855400173651 : Int)-1) * 237974032614752260443948974080000 < (834447861659229103294144793108037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34823108927084440281159106035711 rfl
  have hInt84 : (834447861659229103294144793108037 : Int) * 1099511627776 ≤ (3855400173651 : Int) * 237974032614752260443948974080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203150923687667820162789868044288 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.hi))) = N3.frac (3855400173651) 1099511627776 := root129_rup_cert (3855400173651 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082F02.g.lo = N3.frac (3855400172341) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3855400172341 : Int) * 1099511627776 = (3855400172341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.lo))) = q11EdgeS004G005082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082F02.g.hi = N3.frac (3855400173651) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3855400173651 : Int) * 1099511627776 = (3855400173651 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F02AtanValue.hi))) = q11EdgeS004G005082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082F02.l.lo = N3.frac (3426923168983) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3426923168983 : Int) * 2199023255552 = (3426923168983 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.lo) = q11EdgeS004G005082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082F02.l.hi = N3.frac (1713461584769) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1713461584769 : Int) * 1099511627776 = (1713461584769 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F02LogValue.hi) = q11EdgeS004G005082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082F02.a.lo = N3.frac (396584741927) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (396584741927 : Int) * 274877906944 = (396584741927 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G005082F02AtanValue.lo = q11EdgeS004G005082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082F02.a.hi = N3.frac (793169483855) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (793169483855 : Int) * 549755813888 = (793169483855 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G005082F02AtanValue.hi = q11EdgeS004G005082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082F02_exact : edge (q11EdgeS004G005082X + frequencyEdge 2) q11EdgeS004G005082Y = q11EdgeS004G005082F02 := by
  rw [q11EdgeS004G005082F02U_exact]
  exact q11EdgeS004G005082F02AtU_exact

end Li2Lean.P0.Q11Data
end
