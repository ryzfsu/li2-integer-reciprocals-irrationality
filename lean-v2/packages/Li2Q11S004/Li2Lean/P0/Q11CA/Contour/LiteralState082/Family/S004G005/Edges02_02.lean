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
def q11EdgeS004G005082P02U : Rat := ((370593233590909585709 : Rat) / 216436121822655205000)
def q11EdgeS004G005082P02LogArgument : Rat := ((154577878073403709014451952876782017032681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082P02AtanArgument : Rat := ((370593233590909585709 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082P02U_exact : q11EdgeS004G005082X - pinnedEdge 2 = q11EdgeS004G005082P02U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (16 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (370593233590909585709 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 2) = N3.frac (370593233590909585709) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P02U = N3.frac (370593233590909585709) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (370593233590909585709 : Int) * 216436121822655205000 = (370593233590909585709 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 2) = q11EdgeS004G005082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P02LogArgument_exact : q11EdgeS004G005082P02U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P02LogArgument := by
  have hBridge1 : q11EdgeS004G005082P02U = N3.frac (370593233590909585709) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (370593233590909585709 : Int) * (370593233590909585709 : Int) * (46844594829631244658081196313592025000000 : Int) = (137339344783366476906351952876782017032681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082P02U * q11EdgeS004G005082P02U) = N3.frac (137339344783366476906351952876782017032681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02U ^ 2) = (q11EdgeS004G005082P02U * q11EdgeS004G005082P02U) := pow_two q11EdgeS004G005082P02U
  have hBridge8 : (q11EdgeS004G005082P02U ^ 2) = N3.frac (137339344783366476906351952876782017032681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((137339344783366476906351952876782017032681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (154577878073403709014451952876782017032681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P02U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (154577878073403709014451952876782017032681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P02LogArgument = N3.frac (154577878073403709014451952876782017032681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154577878073403709014451952876782017032681 : Int) * 46844594829631244658081196313592025000000 = (154577878073403709014451952876782017032681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P02U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P02AtanArgument_exact : q11EdgeS004G005082P02U / q11EdgeS004G005082Y = q11EdgeS004G005082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P02U = N3.frac (370593233590909585709) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (370593233590909585709 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (370593233590909585709 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P02U / q11EdgeS004G005082Y) = N3.frac (370593233590909585709) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P02AtanArgument = N3.frac (370593233590909585709) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (370593233590909585709 : Int) * 131295595090000000000 = (370593233590909585709 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P02U / q11EdgeS004G005082Y) = q11EdgeS004G005082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P02LogK : Int := 2
def q11EdgeS004G005082P02LogDown : Rat := ((907042610555 : Rat) / 1099511627776)
def q11EdgeS004G005082P02LogUp : Rat := ((226760652639 : Rat) / 274877906944)
def q11EdgeS004G005082P02LogY : Rat := ((-192469017221 : Rat) / 2006554238331)
theorem q11EdgeS004G005082P02LogK_exact : logRed q11EdgeS004G005082P02LogArgument = q11EdgeS004G005082P02LogK := by
  have hBridge1 : q11EdgeS004G005082P02LogArgument = N3.frac (154577878073403709014451952876782017032681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19432355055878690662743430296971961922279 : Int) * 154577878073403709014451952876782017032681 + (64122920081414909173886882350419421656333 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P02LogArgument.num = (154577878073403709014451952876782017032681 : Int) ∧ q11EdgeS004G005082P02LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-19432355055878690662743430296971961922279) (64122920081414909173886882350419421656333) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 154577878073403709014451952876782017032681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (154577878073403709014451952876782017032681 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 154577878073403709014451952876782017032681 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93689189659262489316162392627184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154577878073403709014451952876782017032681 : Int) * 1 * (93689189659262489316162392627184050000000 : Int) = (154577878073403709014451952876782017032681 : Int) * 46844594829631244658081196313592025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P02LogArgument / pow2z (1 : Int)) = N3.frac (154577878073403709014451952876782017032681) (93689189659262489316162392627184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (93689189659262489316162392627184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93689189659262489316162392627184049999999 rfl
  have hInt41 : (4 : Int) * 93689189659262489316162392627184050000000 < (154577878073403709014451952876782017032681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88976875583161169778706288121609851098042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 154577878073403709014451952876782017032681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082P02LogArgument (1) he hBridge42
theorem q11EdgeS004G005082P02LogDown_exact : rdn (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK) = q11EdgeS004G005082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogArgument = N3.frac (154577878073403709014451952876782017032681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154577878073403709014451952876782017032681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (154577878073403709014451952876782017032681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK) = N3.frac (154577878073403709014451952876782017032681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187378379318524978632324785254368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (907042610555 : Int) * 187378379318524978632324785254368100000000 ≤ (154577878073403709014451952876782017032681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8252420636444690340830363412348199347456 rfl
  have hInt18 : (154577878073403709014451952876782017032681 : Int) * 1099511627776 < ((907042610555 : Int)+1) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179125958682080288291494421842019900652543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK)) = N3.frac (907042610555) 1099511627776 := root129_rdn_cert (907042610555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P02LogDown = N3.frac (907042610555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (907042610555 : Int) * 1099511627776 = (907042610555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK)) = q11EdgeS004G005082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P02LogUp_exact : rup (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK) = q11EdgeS004G005082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogArgument = N3.frac (154577878073403709014451952876782017032681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187378379318524978632324785254368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154577878073403709014451952876782017032681 : Int) * 1 * (187378379318524978632324785254368100000000 : Int) = (154577878073403709014451952876782017032681 : Int) * 46844594829631244658081196313592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK) = N3.frac (154577878073403709014451952876782017032681) (187378379318524978632324785254368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187378379318524978632324785254368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((907042610556 : Int)-1) * 187378379318524978632324785254368100000000 < (154577878073403709014451952876782017032681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8252420636444690340830363412348199347455 rfl
  have hInt18 : (154577878073403709014451952876782017032681 : Int) * 1099511627776 ≤ (907042610556 : Int) * 187378379318524978632324785254368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179125958682080288291494421842019900652544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK)) = N3.frac (907042610556) 1099511627776 := root129_rup_cert (907042610556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P02LogUp = N3.frac (226760652639) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (907042610556 : Int) * 274877906944 = (226760652639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P02LogArgument / pow2z q11EdgeS004G005082P02LogK)) = q11EdgeS004G005082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P02LogY_exact : logCoordinate q11EdgeS004G005082P02LogDown = q11EdgeS004G005082P02LogY := by
  have hBridge1 : q11EdgeS004G005082P02LogDown = N3.frac (907042610555) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((907042610555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-192469017221 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P02LogDown - (1 : Rat)) = N3.frac (-192469017221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((907042610555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2006554238331 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P02LogDown + (1 : Rat)) = N3.frac (2006554238331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-192469017221 : Int) * 1099511627776 * (2006554238331 : Int) = (-192469017221 : Int) * 1099511627776 * (2006554238331 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P02LogDown - (1 : Rat)) / (q11EdgeS004G005082P02LogDown + (1 : Rat))) = N3.frac (-192469017221) (2006554238331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P02LogDown = ((q11EdgeS004G005082P02LogDown - (1 : Rat)) / (q11EdgeS004G005082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P02LogDown = N3.frac (-192469017221) (2006554238331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt23 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-192469017221 : Int) * 2006554238331 = (-192469017221 : Int) * 2006554238331 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P02LogDown = q11EdgeS004G005082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P02LogH0 : Rat := ((136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844 : Rat) / 135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795)
def q11EdgeS004G005082P02LogH1 : Rat := ((11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289 : Rat) / 33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595)
def q11EdgeS004G005082P02LogH2 : Rat := ((1686320589056600537378430476422946579200251993844586941191212582821287013664 : Rat) / 8376158668980922399750246665380417930563611082983385620055170025809892363395)
def q11EdgeS004G005082P02LogH3 : Rat := ((59868041767912866392441582333911005041762324663917 : Rat) / 416076401095679600224558145569798028913545035747839)
def q11EdgeS004G005082P02LogH4 : Rat := ((1652676219567231607310620 : Rat) / 14762953008335031682107057)
def q11EdgeS004G005082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P02LogP1 : Rat := ((37044322590017594562841 : Rat) / 4026259911364099549665561)
def q11EdgeS004G005082P02LogP2 : Rat := ((1372281836153287865423424371325021565897991281 : Rat) / 16210768873857646761995771905316806321306949444721)
def q11EdgeS004G005082P02LogP3 : Rat := ((50835251022884065074879601242888999817006821056748210220189224589321 : Rat) / 65268768849201992725326597392574685173222943503766641195235091110206953481)
def q11EdgeS004G005082P02LogP4 : Rat := ((1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961 : Rat) / 262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841)
def q11EdgeS004G005082P02LogP5 : Rat := ((69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201 : Rat) / 1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801)
def q11EdgeS004G005082P02LogP6 : Rat := ((2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041 : Rat) / 4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361)
theorem q11EdgeS004G005082P02LogH6_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 6 0 = q11EdgeS004G005082P02LogH6 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P02LogH5_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 5 1 = q11EdgeS004G005082P02LogH5 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37044322590017594562841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4026259911364099549665561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH6)) = q11EdgeS004G005082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 5 0 q11EdgeS004G005082P02LogH6 q11EdgeS004G005082P02LogH5 q11EdgeS004G005082P02LogH6_exact hBridge32
theorem q11EdgeS004G005082P02LogH4_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 4 2 = q11EdgeS004G005082P02LogH4 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH4 = N3.frac (1652676219567231607310620) (14762953008335031682107057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44288859025005095046321171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37044322590017594562841 : Int) * (1 : Int) * (44288859025005095046321171 : Int) = (37044322590017594562841 : Int) * 4026259911364099549665561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH5) = N3.frac (37044322590017594562841) (44288859025005095046321171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44288859025005095046321171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14762953008335031682107057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44288859025005095046321171 + (37044322590017594562841 : Int) * 9) * (14762953008335031682107057 : Int) = (1652676219567231607310620 : Int) * 9 * 44288859025005095046321171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH5)) = N3.frac (1652676219567231607310620) (14762953008335031682107057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14762953008335031682107057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14762953008335031682107057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1652676219567231607310620 : Int) * 14762953008335031682107057 = (1652676219567231607310620 : Int) * 14762953008335031682107057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH5)) = q11EdgeS004G005082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 4 1 q11EdgeS004G005082P02LogH5 q11EdgeS004G005082P02LogH4 q11EdgeS004G005082P02LogH5_exact hBridge32
theorem q11EdgeS004G005082P02LogH3_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 3 3 = q11EdgeS004G005082P02LogH3 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH3 = N3.frac (59868041767912866392441582333911005041762324663917) (416076401095679600224558145569798028913545035747839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P02LogH4 = N3.frac (1652676219567231607310620) (14762953008335031682107057) := rfl
  have hInt19 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14762953008335031682107057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59439485870811371460651163652828289844792147963977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37044322590017594562841 : Int) * (1652676219567231607310620 : Int) * (59439485870811371460651163652828289844792147963977 : Int) = (61222271014499275970059811583245028138596671420 : Int) * 4026259911364099549665561 * 14762953008335031682107057 := rfl
  have hBridge23 : ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH4) = N3.frac (61222271014499275970059811583245028138596671420) (59439485870811371460651163652828289844792147963977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59439485870811371460651163652828289844792147963977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (416076401095679600224558145569798028913545035747839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59439485870811371460651163652828289844792147963977 + (61222271014499275970059811583245028138596671420 : Int) * 7) * (416076401095679600224558145569798028913545035747839 : Int) = (59868041767912866392441582333911005041762324663917 : Int) * 7 * 59439485870811371460651163652828289844792147963977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH4)) = N3.frac (59868041767912866392441582333911005041762324663917) (416076401095679600224558145569798028913545035747839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (416076401095679600224558145569798028913545035747839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (416076401095679600224558145569798028913545035747839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59868041767912866392441582333911005041762324663917 : Int) * 416076401095679600224558145569798028913545035747839 = (59868041767912866392441582333911005041762324663917 : Int) * 416076401095679600224558145569798028913545035747839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH4)) = q11EdgeS004G005082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 3 2 q11EdgeS004G005082P02LogH4 q11EdgeS004G005082P02LogH3 q11EdgeS004G005082P02LogH4_exact hBridge32
theorem q11EdgeS004G005082P02LogH2_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 2 4 = q11EdgeS004G005082P02LogH2 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH2 = N3.frac (1686320589056600537378430476422946579200251993844586941191212582821287013664) (8376158668980922399750246665380417930563611082983385620055170025809892363395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P02LogH3 = N3.frac (59868041767912866392441582333911005041762324663917) (416076401095679600224558145569798028913545035747839) := rfl
  have hInt19 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (416076401095679600224558145569798028913545035747839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1675231733796184479950049333076083586112722216596677124011034005161978472679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37044322590017594562841 : Int) * (59868041767912866392441582333911005041762324663917 : Int) * (1675231733796184479950049333076083586112722216596677124011034005161978472679 : Int) = (2217771052083211485676228669372598617505955449581963436035715531861708197 : Int) * 4026259911364099549665561 * 416076401095679600224558145569798028913545035747839 := rfl
  have hBridge23 : ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH3) = N3.frac (2217771052083211485676228669372598617505955449581963436035715531861708197) (1675231733796184479950049333076083586112722216596677124011034005161978472679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1675231733796184479950049333076083586112722216596677124011034005161978472679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8376158668980922399750246665380417930563611082983385620055170025809892363395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1675231733796184479950049333076083586112722216596677124011034005161978472679 + (2217771052083211485676228669372598617505955449581963436035715531861708197 : Int) * 5) * (8376158668980922399750246665380417930563611082983385620055170025809892363395 : Int) = (1686320589056600537378430476422946579200251993844586941191212582821287013664 : Int) * 5 * 1675231733796184479950049333076083586112722216596677124011034005161978472679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH3)) = N3.frac (1686320589056600537378430476422946579200251993844586941191212582821287013664) (8376158668980922399750246665380417930563611082983385620055170025809892363395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8376158668980922399750246665380417930563611082983385620055170025809892363395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8376158668980922399750246665380417930563611082983385620055170025809892363395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1686320589056600537378430476422946579200251993844586941191212582821287013664 : Int) * 8376158668980922399750246665380417930563611082983385620055170025809892363395 = (1686320589056600537378430476422946579200251993844586941191212582821287013664 : Int) * 8376158668980922399750246665380417930563611082983385620055170025809892363395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH3)) = q11EdgeS004G005082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 2 3 q11EdgeS004G005082P02LogH3 q11EdgeS004G005082P02LogH2 q11EdgeS004G005082P02LogH3_exact hBridge32
theorem q11EdgeS004G005082P02LogH1_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 1 5 = q11EdgeS004G005082P02LogH1 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH1 = N3.frac (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289) (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P02LogH2 = N3.frac (1686320589056600537378430476422946579200251993844586941191212582821287013664) (8376158668980922399750246665380417930563611082983385620055170025809892363395) := rfl
  have hInt19 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8376158668980922399750246665380417930563611082983385620055170025809892363395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37044322590017594562841 : Int) * (1686320589056600537378430476422946579200251993844586941191212582821287013664 : Int) * (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) = (62468603891201204148988159971559761522646492171751697792017371921423325214332392921194408473659424 : Int) * 4026259911364099549665561 * 8376158668980922399750246665380417930563611082983385620055170025809892363395 := rfl
  have hBridge23 : ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH2) = N3.frac (62468603891201204148988159971559761522646492171751697792017371921423325214332392921194408473659424) (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 + (62468603891201204148988159971559761522646492171751697792017371921423325214332392921194408473659424 : Int) * 3) * (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) = (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289 : Int) * 3 * 33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH2)) = N3.frac (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289) (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289 : Int) * 33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 = (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289 : Int) * 33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH2)) = q11EdgeS004G005082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 1 4 q11EdgeS004G005082P02LogH2 q11EdgeS004G005082P02LogH1 q11EdgeS004G005082P02LogH2_exact hBridge32
theorem q11EdgeS004G005082P02LogH0_exact : hsum (q11EdgeS004G005082P02LogY ^ 2) 0 6 = q11EdgeS004G005082P02LogH0 := by
  have hBridge1 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt2 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge6 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge8 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P02LogH0 = N3.frac (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844) (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P02LogH1 = N3.frac (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289) (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595) := rfl
  have hInt19 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37044322590017594562841 : Int) * (11303999223938788764555512572111987259875242139377845114622520211242717594596856241135768201849839289 : Int) * (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) = (418748993808897030332762171934572490380171622869407902670773539560582566142365286185909976005985387684212495079816061260049 : Int) * 4026259911364099549665561 * 33724591860142762681219573236421282495057786941618280250491508517963882808147571544643721380128539595 := rfl
  have hBridge23 : ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH1) = N3.frac (418748993808897030332762171934572490380171622869407902670773539560582566142365286185909976005985387684212495079816061260049) (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 + (418748993808897030332762171934572490380171622869407902670773539560582566142365286185909976005985387684212495079816061260049 : Int) * 1) * (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) = (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844 : Int) * 1 * 135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH1)) = N3.frac (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844) (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844 : Int) * 135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 = (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844 : Int) * 135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P02LogY ^ 2) * q11EdgeS004G005082P02LogH1)) = q11EdgeS004G005082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 0 5 q11EdgeS004G005082P02LogH1 q11EdgeS004G005082P02LogH0 q11EdgeS004G005082P02LogH1_exact hBridge32
theorem q11EdgeS004G005082P02LogP0_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P02LogP0 := by
  have hBridge1 : q11EdgeS004G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P02LogP1_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P02LogP1 := by
  have hBridge1 : q11EdgeS004G005082P02LogP1 = N3.frac (37044322590017594562841) (4026259911364099549665561) := rfl
  have hBridge2 : q11EdgeS004G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt4 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge8 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge10 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37044322590017594562841 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 1 * 4026259911364099549665561 := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogP0 * (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37044322590017594562841 : Int) * 4026259911364099549665561 = (37044322590017594562841 : Int) * 4026259911364099549665561 := rfl
  have hBridge19 : (q11EdgeS004G005082P02LogP0 * (q11EdgeS004G005082P02LogY ^ 2)) = q11EdgeS004G005082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 0 q11EdgeS004G005082P02LogP0 q11EdgeS004G005082P02LogP1 q11EdgeS004G005082P02LogP0_exact hBridge19
theorem q11EdgeS004G005082P02LogP2_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P02LogP2 := by
  have hBridge1 : q11EdgeS004G005082P02LogP2 = N3.frac (1372281836153287865423424371325021565897991281) (16210768873857646761995771905316806321306949444721) := rfl
  have hBridge2 : q11EdgeS004G005082P02LogP1 = N3.frac (37044322590017594562841) (4026259911364099549665561) := rfl
  have hBridge3 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt4 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge8 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge10 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge9.trans hBridge8
  have hInt11 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16210768873857646761995771905316806321306949444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37044322590017594562841 : Int) * (37044322590017594562841 : Int) * (16210768873857646761995771905316806321306949444721 : Int) = (1372281836153287865423424371325021565897991281 : Int) * 4026259911364099549665561 * 4026259911364099549665561 := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogP1 * (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (1372281836153287865423424371325021565897991281) (16210768873857646761995771905316806321306949444721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16210768873857646761995771905316806321306949444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16210768873857646761995771905316806321306949444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1372281836153287865423424371325021565897991281 : Int) * 16210768873857646761995771905316806321306949444721 = (1372281836153287865423424371325021565897991281 : Int) * 16210768873857646761995771905316806321306949444721 := rfl
  have hBridge19 : (q11EdgeS004G005082P02LogP1 * (q11EdgeS004G005082P02LogY ^ 2)) = q11EdgeS004G005082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 1 q11EdgeS004G005082P02LogP1 q11EdgeS004G005082P02LogP2 q11EdgeS004G005082P02LogP1_exact hBridge19
theorem q11EdgeS004G005082P02LogP3_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P02LogP3 := by
  have hBridge1 : q11EdgeS004G005082P02LogP3 = N3.frac (50835251022884065074879601242888999817006821056748210220189224589321) (65268768849201992725326597392574685173222943503766641195235091110206953481) := rfl
  have hBridge2 : q11EdgeS004G005082P02LogP2 = N3.frac (1372281836153287865423424371325021565897991281) (16210768873857646761995771905316806321306949444721) := rfl
  have hBridge3 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt4 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge8 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge10 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge9.trans hBridge8
  have hInt11 : (16210768873857646761995771905316806321306949444721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65268768849201992725326597392574685173222943503766641195235091110206953481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1372281836153287865423424371325021565897991281 : Int) * (37044322590017594562841 : Int) * (65268768849201992725326597392574685173222943503766641195235091110206953481 : Int) = (50835251022884065074879601242888999817006821056748210220189224589321 : Int) * 16210768873857646761995771905316806321306949444721 * 4026259911364099549665561 := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogP2 * (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (50835251022884065074879601242888999817006821056748210220189224589321) (65268768849201992725326597392574685173222943503766641195235091110206953481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65268768849201992725326597392574685173222943503766641195235091110206953481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65268768849201992725326597392574685173222943503766641195235091110206953481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50835251022884065074879601242888999817006821056748210220189224589321 : Int) * 65268768849201992725326597392574685173222943503766641195235091110206953481 = (50835251022884065074879601242888999817006821056748210220189224589321 : Int) * 65268768849201992725326597392574685173222943503766641195235091110206953481 := rfl
  have hBridge19 : (q11EdgeS004G005082P02LogP2 * (q11EdgeS004G005082P02LogY ^ 2)) = q11EdgeS004G005082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 2 q11EdgeS004G005082P02LogP2 q11EdgeS004G005082P02LogP3 q11EdgeS004G005082P02LogP2_exact hBridge19
theorem q11EdgeS004G005082P02LogP4_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P02LogP4 := by
  have hBridge1 : q11EdgeS004G005082P02LogP4 = N3.frac (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961) (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841) := rfl
  have hBridge2 : q11EdgeS004G005082P02LogP3 = N3.frac (50835251022884065074879601242888999817006821056748210220189224589321) (65268768849201992725326597392574685173222943503766641195235091110206953481) := rfl
  have hBridge3 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt4 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge8 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge10 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge9.trans hBridge8
  have hInt11 : (65268768849201992725326597392574685173222943503766641195235091110206953481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50835251022884065074879601242888999817006821056748210220189224589321 : Int) * (37044322590017594562841 : Int) * (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 : Int) = (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961 : Int) * 65268768849201992725326597392574685173222943503766641195235091110206953481 * 4026259911364099549665561 := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogP3 * (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961) (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961 : Int) * 262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 = (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961 : Int) * 262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 := rfl
  have hBridge19 : (q11EdgeS004G005082P02LogP3 * (q11EdgeS004G005082P02LogY ^ 2)) = q11EdgeS004G005082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 3 q11EdgeS004G005082P02LogP3 q11EdgeS004G005082P02LogP4 q11EdgeS004G005082P02LogP3_exact hBridge19
theorem q11EdgeS004G005082P02LogP5_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P02LogP5 := by
  have hBridge1 : q11EdgeS004G005082P02LogP5 = N3.frac (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201) (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801) := rfl
  have hBridge2 : q11EdgeS004G005082P02LogP4 = N3.frac (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961) (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841) := rfl
  have hBridge3 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt4 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge8 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge10 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge9.trans hBridge8
  have hInt11 : (262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1883157437836239202823052597064162555298228679668253359815433164940600790820337870752020961 : Int) * (37044322590017594562841 : Int) * (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 : Int) = (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201 : Int) * 262789027481631916996516155088997006454995742402220365588245520919199086816734323724496530234767841 * 4026259911364099549665561 := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogP4 * (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201) (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201 : Int) * 1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 = (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201 : Int) * 1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 := rfl
  have hBridge19 : (q11EdgeS004G005082P02LogP4 * (q11EdgeS004G005082P02LogY ^ 2)) = q11EdgeS004G005082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 4 q11EdgeS004G005082P02LogP4 q11EdgeS004G005082P02LogP5 q11EdgeS004G005082P02LogP4_exact hBridge19
theorem q11EdgeS004G005082P02LogP6_exact : (q11EdgeS004G005082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P02LogP6 := by
  have hBridge1 : q11EdgeS004G005082P02LogP6 = N3.frac (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041) (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361) := rfl
  have hBridge2 : q11EdgeS004G005082P02LogP5 = N3.frac (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201) (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801) := rfl
  have hBridge3 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hInt4 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge8 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge10 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge9.trans hBridge8
  have hInt11 : (1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69760291614996649953661105355903302570188790525408785464854660565416275906539889735577973104333607558726063710201 : Int) * (37044322590017594562841 : Int) * (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 : Int) = (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041 : Int) * 1058056926495653242824265436580826671235993736919544670574478906720542656087254741649324464684586876753265621187386028023801 * 4026259911364099549665561 := rfl
  have hBridge15 : (q11EdgeS004G005082P02LogP5 * (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041) (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041 : Int) * 4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 = (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041 : Int) * 4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 := rfl
  have hBridge19 : (q11EdgeS004G005082P02LogP5 * (q11EdgeS004G005082P02LogY ^ 2)) = q11EdgeS004G005082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02LogY ^ 2) 5 q11EdgeS004G005082P02LogP5 q11EdgeS004G005082P02LogP6 q11EdgeS004G005082P02LogP5_exact hBridge19
def q11EdgeS004G005082P02LogPositive : QI := ⟨((328166398885 : Rat) / 274877906944), ((1312665595543 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P02LogPositive_exact : logPos q11EdgeS004G005082P02LogArgument q11EdgeS004G005082P02LogK = q11EdgeS004G005082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P02LogArgument q11EdgeS004G005082P02LogK q11EdgeS004G005082P02LogDown q11EdgeS004G005082P02LogUp q11EdgeS004G005082P02LogY q11EdgeS004G005082P02LogH0 q11EdgeS004G005082P02LogP6 q11EdgeS004G005082P02LogPositive
    q11EdgeS004G005082P02LogDown_exact q11EdgeS004G005082P02LogUp_exact q11EdgeS004G005082P02LogY_exact q11EdgeS004G005082P02LogH0_exact q11EdgeS004G005082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P02LogDown = N3.frac (907042610555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P02LogUp = N3.frac (226760652639) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G005082P02LogY = N3.frac (-192469017221) (2006554238331) := rfl
  have hBridge7 : q11EdgeS004G005082P02LogH0 = N3.frac (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844) (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795) := rfl
  have hBridge8 : q11EdgeS004G005082P02LogP6 = N3.frac (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041) (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (907042610555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 907042610554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2006554238331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2006554238330 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-192469017221 : Int) * 1 < (0 : Int) * 2006554238331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192469017220 rfl
  have hBridge16 : q11EdgeS004G005082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082P02LogY) = N3.frac (192469017221) (2006554238331) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-192469017221) (2006554238331))
  have hInt18 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-192469017221 : Int) * (136202721227417729859446826533140661965666034527544307293062233235363556764006723797849216277194634571019967214127689657647844 : Int) * (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) = (-26214803897466925305678597165540849795085115710216705879228910862401906953007421155608031330416727630818444017270797695210766481189521524 : Int) * 2006554238331 * 135783972233608832829114064361206089475285862904674899390391459695802974197864358511663306301188649183335754719047873596387795 := rfl
  have hBridge22 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0) = N3.frac (-26214803897466925305678597165540849795085115710216705879228910862401906953007421155608031330416727630818444017270797695210766481189521524) (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26214803897466925305678597165540849795085115710216705879228910862401906953007421155608031330416727630818444017270797695210766481189521524 : Int) * (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) = (-52429607794933850611357194331081699590170231420433411758457821724803813906014842311216062660833455261636888034541595390421532962379043048 : Int) * 1 * 272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) = N3.frac (-52429607794933850611357194331081699590170231420433411758457821724803813906014842311216062660833455261636888034541595390421532962379043048) (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8547945509348276930054770107083290372321772839194706609809997752028341085466552439894747312800799672067800631425130078230553103839287722604911931526163769664491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192469017221 : Int) * (2584222746559635384487357082275672871312651635752569263868312243733307195040558307325542046108103722905150279029198356066443701107241041 : Int) * (8547945509348276930054770107083290372321772839194706609809997752028341085466552439894747312800799672067800631425130078230553103839287722604911931526163769664491 : Int) = (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * 2006554238331 * 4260012187090560417798083267556371337299786424486611511821455853223459787708757290099799759201807308321561758038405506744064837537176137563298017361 := rfl
  have hBridge32 : ((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) = N3.frac (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061) (8547945509348276930054770107083290372321772839194706609809997752028341085466552439894747312800799672067800631425130078230553103839287722604911931526163769664491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2006554238331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-192469017221 : Int) * (-192469017221 : Int) * (4026259911364099549665561 : Int) = (37044322590017594562841 : Int) * 2006554238331 * 2006554238331 := rfl
  have hBridge37 : (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) = N3.frac (37044322590017594562841) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082P02LogY ^ 2) = (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogY) := pow_two q11EdgeS004G005082P02LogY
  have hBridge39 : (q11EdgeS004G005082P02LogY ^ 2) = N3.frac (37044322590017594562841) (4026259911364099549665561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4026259911364099549665561 - (37044322590017594562841 : Int) * 1) * (4026259911364099549665561 : Int) = (3989215588774081955102720 : Int) * 1 * 4026259911364099549665561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2)) = N3.frac (3989215588774081955102720) (4026259911364099549665561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8547945509348276930054770107083290372321772839194706609809997752028341085466552439894747312800799672067800631425130078230553103839287722604911931526163769664491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4026259911364099549665561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8469298611755690158617704998746258814064883142672205594449716580593887009869143410159175776766721848048757813837576741752954000336710166265625137000776801976320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3989215588774081955102720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * 4026259911364099549665561 * (8469298611755690158617704998746258814064883142672205594449716580593887009869143410159175776766721848048757813837576741752954000336710166265625137000776801976320 : Int) = (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * 8547945509348276930054770107083290372321772839194706609809997752028341085466552439894747312800799672067800631425130078230553103839287722604911931526163769664491 * (3989215588774081955102720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))) = N3.frac (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061) (8469298611755690158617704998746258814064883142672205594449716580593887009869143410159175776766721848048757813837576741752954000336710166265625137000776801976320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8469298611755690158617704998746258814064883142672205594449716580593887009869143410159175776766721848048757813837576741752954000336710166265625137000776801976320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * (4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 : Int) = (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * 1 * 8469298611755690158617704998746258814064883142672205594449716580593887009869143410159175776766721848048757813837576741752954000336710166265625137000776801976320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2)))) = N3.frac (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061) (4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G005082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((226760652639 : Int) * 1099511627776 - (907042610555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082P02LogUp - q11EdgeS004G005082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (907042610555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (907042610555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (907042610555 : Int) = (1 : Int) * 1099511627776 * (907042610555 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082P02LogUp - q11EdgeS004G005082P02LogDown) / q11EdgeS004G005082P02LogDown) = N3.frac (1) (907042610555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (65213599310518814221356328490346192868299600198575983077262817670572929975992404258225653481103758229975435166549340911497745802592668280245313554905981375217664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52429607794933850611357194331081699590170231420433411758457821724803813906014842311216062660833455261636888034541595390421532962379043048 : Int) * 4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 - (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * 272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145) * (65213599310518814221356328490346192868299600198575983077262817670572929975992404258225653481103758229975435166549340911497745802592668280245313554905981375217664 : Int) = (-12549180523739333951001220667338890396485942451522209670203949765598895517867574087078208637846166030126757463632125642764218502212129726318383593922630063806173 : Int) * 272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 * 4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) = N3.frac (-12549180523739333951001220667338890396485942451522209670203949765598895517867574087078208637846166030126757463632125642764218502212129726318383593922630063806173) (65213599310518814221356328490346192868299600198575983077262817670572929975992404258225653481103758229975435166549340911497745802592668280245313554905981375217664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65213599310518814221356328490346192868299600198575983077262817670572929975992404258225653481103758229975435166549340911497745802592668280245313554905981375217664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12549180523739333951001220667338890396485942451522209670203949765598895517867574087078208637846166030126757463632125642764218502212129726318383593922630063806173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 65213599310518814221356328490346192868299600198575983077262817670572929975992404258225653481103758229975435166549340911497745802592668280245313554905981375217664) * (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 : Int) = (37124664530165140612698688341660485170453071127030616964797489920993072410813360329190578822302896685914566696086500597881199315265561991023122446856636515262196681287588161663 : Int) * 65213599310518814221356328490346192868299600198575983077262817670572929975992404258225653481103758229975435166549340911497745802592668280245313554905981375217664 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogK : Rat) * L2.lo)) = N3.frac (37124664530165140612698688341660485170453071127030616964797489920993072410813360329190578822302896685914566696086500597881199315265561991023122446856636515262196681287588161663) (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52429607794933850611357194331081699590170231420433411758457821724803813906014842311216062660833455261636888034541595390421532962379043048 : Int) * 4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 + (497382812310486381320378086525292795738037264556835072942465482315311051853544422646094362525540191471485581204063733555577242528636552688026967061 : Int) * 272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145) * (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 : Int) = (-62745902618620072801910288433971113757104817167067390612277996226761337905061312533405597348143331618804854128674019434315666696093089736242507940499194166103471 : Int) * 272457904982766624356816879295819596931601260089182030005460991629839221849040163580222482355102742842011040488118144901725077709129570145 * 4234649305877845079308852499373129407032441571336102797224858290296943504934571705079587888383360924024378906918788370876477000168355083132812568500388400988160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) = N3.frac (-62745902618620072801910288433971113757104817167067390612277996226761337905061312533405597348143331618804854128674019434315666696093089736242507940499194166103471) (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (907042610555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62745902618620072801910288433971113757104817167067390612277996226761337905061312533405597348143331618804854128674019434315666696093089736242507940499194166103471 : Int) * 907042610555 + (1 : Int) * 326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320) * (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 : Int) = (-62745902618260588040380639867121727609909018225882224472580201094673730918169877772523508546381781538563465582863689164486321628387613125351621764427725219286447 : Int) * 326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 * 907042610555 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogUp - q11EdgeS004G005082P02LogDown) / q11EdgeS004G005082P02LogDown)) = N3.frac (-62745902618260588040380639867121727609909018225882224472580201094673730918169877772523508546381781538563465582863689164486321628387613125351621764427725219286447) (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62745902618260588040380639867121727609909018225882224472580201094673730918169877772523508546381781538563465582863689164486321628387613125351621764427725219286447 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320) * (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 : Int) = (37124664530206728605870151303112770223204064599762425227348086514402277513918964581011454366146068058771906390119930376136139847409968206247891434818534535295734654267044091777 : Int) * 326067996552594071106781642451730964341498000992879915386314088352864649879962021291128267405518791149877175832746704557488729012963341401226567774529906876088320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogUp - q11EdgeS004G005082P02LogDown) / q11EdgeS004G005082P02LogDown)) + ((q11EdgeS004G005082P02LogK : Rat) * L2.hi)) = N3.frac (37124664530206728605870151303112770223204064599762425227348086514402277513918964581011454366146068058771906390119930376136139847409968206247891434818534535295734654267044091777) (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1312665595540 : Int) * 31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 ≤ (37124664530165140612698688341660485170453071127030616964797489920993072410813360329190578822302896685914566696086500597881199315265561991023122446856636515262196681287588161663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17052994330946408234960020325158718751508889604186729733757112914635223775243729942609987205459231770955028613718019926280603175018972374617749410590907199981139215192569151488 rfl
  have hInt115 : (37124664530165140612698688341660485170453071127030616964797489920993072410813360329190578822302896685914566696086500597881199315265561991023122446856636515262196681287588161663 : Int) * 1099511627776 < ((1312665595540 : Int)+1) * 31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14043273040478655003830648396205394516532530473411833974196730045041962225576622734842888638115176869894769191376384728936446329543724215922809192174167232018860784807430848511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogK : Rat) * L2.lo))) = N3.frac (1312665595540) 1099511627776 := root129_rdn_cert (1312665595540 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1312665595543 : Int)-1) * 31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 < (37124664530206728605870151303112770223204064599762425227348086514402277513918964581011454366146068058771906390119930376136139847409968206247891434818534535295734654267044091777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586941655988695175074162187429352219927621697922444297124963173169695521240505776218846550808605704929603452809603828022233760650722861087272878647553118930233541692806397951 rfl
  have hInt119 : (37124664530206728605870151303112770223204064599762425227348086514402277513918964581011454366146068058771906390119930376136139847409968206247891434818534535295734654267044091777 : Int) * 1099511627776 ≤ (1312665595543 : Int) * 31096267371425063238790668721364113268041420077598563707953842959677186000820352677452875843574408640849797805094404655217049504562696590540558602765074432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30509325715436368063716506533934761048113798379676119410828879786507490479579846901234029292765802935920194352284800827194815743911973729453285724117521313069766458307193602048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogUp - q11EdgeS004G005082P02LogDown) / q11EdgeS004G005082P02LogDown)) + ((q11EdgeS004G005082P02LogK : Rat) * L2.hi))) = N3.frac (1312665595543) 1099511627776 := root129_rup_cert (1312665595543 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082P02LogPositive.lo = N3.frac (328166398885) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G005082P02LogPositive.hi = N3.frac (1312665595543) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1312665595540 : Int) * 274877906944 = (328166398885 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogK : Rat) * L2.lo))) = q11EdgeS004G005082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1312665595543 : Int) * 1099511627776 = (1312665595543 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082P02LogY * q11EdgeS004G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P02LogY) * q11EdgeS004G005082P02LogP6) / ((1 : Rat) - (q11EdgeS004G005082P02LogY ^ 2))))) + ((q11EdgeS004G005082P02LogUp - q11EdgeS004G005082P02LogDown) / q11EdgeS004G005082P02LogDown)) + ((q11EdgeS004G005082P02LogK : Rat) * L2.hi))) = q11EdgeS004G005082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082P02LogValue : QI := ⟨((328166398885 : Rat) / 274877906944), ((1312665595543 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P02LogValue_exact : logI q11EdgeS004G005082P02LogArgument = q11EdgeS004G005082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P02LogArgument q11EdgeS004G005082P02LogK q11EdgeS004G005082P02LogPositive q11EdgeS004G005082P02LogValue q11EdgeS004G005082P02LogK_exact q11EdgeS004G005082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P02LogArgument = N3.frac (154577878073403709014451952876782017032681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (154577878073403709014451952876782017032681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154577878073403709014451952876782017032680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P02LogPositive.lo = N3.frac (328166398885) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G005082P02LogPositive.hi = N3.frac (1312665595543) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082P02LogValue.lo = N3.frac (328166398885) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G005082P02LogValue.hi = N3.frac (1312665595543) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (328166398885 : Int) * 274877906944 = (328166398885 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G005082P02LogPositive.lo = q11EdgeS004G005082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1312665595543 : Int) * 1099511627776 = (1312665595543 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082P02LogPositive.hi = q11EdgeS004G005082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P02AtanMagnitude : Rat := ((370593233590909585709 : Rat) / 131295595090000000000)
def q11EdgeS004G005082P02AtanReduced : Rat := ((131295595090000000000 : Rat) / 370593233590909585709)
def q11EdgeS004G005082P02AtanRatio : Rat := ((154589146769090414291 : Rat) / 1613668529453638342836)
def q11EdgeS004G005082P02AtanDown : Rat := ((105333010651 : Rat) / 1099511627776)
def q11EdgeS004G005082P02AtanUp : Rat := ((26333252663 : Rat) / 274877906944)
def q11EdgeS004G005082P02AtanIndex : Nat := 1
theorem q11EdgeS004G005082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P02AtanArgument = q11EdgeS004G005082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P02AtanArgument = N3.frac (370593233590909585709) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (370593233590909585709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370593233590909585709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P02AtanMagnitude = N3.frac (370593233590909585709) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (370593233590909585709 : Int) * 131295595090000000000 = (370593233590909585709 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P02AtanArgument = q11EdgeS004G005082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P02AtanMagnitude = q11EdgeS004G005082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P02AtanMagnitude = N3.frac (370593233590909585709) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (370593233590909585709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239297638500909585708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (370593233590909585709 : Int) = (131295595090000000000 : Int) * 1 * (370593233590909585709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P02AtanMagnitude) = N3.frac (131295595090000000000) (370593233590909585709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P02AtanReduced = N3.frac (131295595090000000000) (370593233590909585709) := rfl
  have hInt14 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 370593233590909585709 = (131295595090000000000 : Int) * 370593233590909585709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P02AtanMagnitude) = q11EdgeS004G005082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P02AtanIndex_exact : atIdx q11EdgeS004G005082P02AtanReduced = q11EdgeS004G005082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P02AtanReduced = N3.frac (131295595090000000000) (370593233590909585709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (370593233590909585709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370593233590909585708 rfl
  have hInt12 : (1 : Int) * 370593233590909585709 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679771527129090414291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (370593233590909585709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370593233590909585708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131295595090000000000 : Int) * 8 < (3 : Int) * 370593233590909585709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61414940052728757126 rfl
  have hBridge25 : q11EdgeS004G005082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082P02AtanIndex]
theorem q11EdgeS004G005082P02AtanRatio_exact : (q11EdgeS004G005082P02AtanReduced - (q11EdgeS004G005082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P02AtanReduced * ((q11EdgeS004G005082P02AtanIndex : Rat) / 4)) = q11EdgeS004G005082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P02AtanReduced = N3.frac (131295595090000000000) (370593233590909585709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1482372934363638342836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (1 : Int) * 370593233590909585709) * (1482372934363638342836 : Int) = (154589146769090414291 : Int) * 370593233590909585709 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082P02AtanReduced - ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (154589146769090414291) (1482372934363638342836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (370593233590909585709 : Int) = (32823898772500000000 : Int) * 370593233590909585709 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082P02AtanReduced * ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (370593233590909585709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 370593233590909585709 + (32823898772500000000 : Int) * 1) * (370593233590909585709 : Int) = (403417132363409585709 : Int) * 1 * 370593233590909585709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P02AtanReduced * ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (403417132363409585709) (370593233590909585709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1482372934363638342836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (370593233590909585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1613668529453638342836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403417132363409585709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (154589146769090414291 : Int) * 370593233590909585709 * (1613668529453638342836 : Int) = (154589146769090414291 : Int) * 1482372934363638342836 * (403417132363409585709 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P02AtanReduced - ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P02AtanReduced * ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (154589146769090414291) (1613668529453638342836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P02AtanRatio = N3.frac (154589146769090414291) (1613668529453638342836) := rfl
  have hInt35 : (1613668529453638342836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1613668529453638342836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (154589146769090414291 : Int) * 1613668529453638342836 = (154589146769090414291 : Int) * 1613668529453638342836 := rfl
  have hBridge38 : ((q11EdgeS004G005082P02AtanReduced - ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P02AtanReduced * ((q11EdgeS004G005082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P02AtanDown_exact : rdn q11EdgeS004G005082P02AtanRatio = q11EdgeS004G005082P02AtanDown := by
  have hBridge1 : q11EdgeS004G005082P02AtanRatio = N3.frac (154589146769090414291) (1613668529453638342836) := rfl
  have hInt2 : 0 < (1613668529453638342836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105333010651 : Int) * 1613668529453638342836 ≤ (154589146769090414291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461977843369245400580 rfl
  have hInt4 : (154589146769090414291 : Int) * 1099511627776 < ((105333010651 : Int)+1) * 1613668529453638342836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151690686084392942255 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P02AtanRatio) = N3.frac (105333010651) 1099511627776 := root129_rdn_cert (105333010651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105333010651 : Int) * 1099511627776 = (105333010651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P02AtanRatio) = q11EdgeS004G005082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P02AtanUp_exact : rup q11EdgeS004G005082P02AtanRatio = q11EdgeS004G005082P02AtanUp := by
  have hBridge1 : q11EdgeS004G005082P02AtanRatio = N3.frac (154589146769090414291) (1613668529453638342836) := rfl
  have hInt2 : 0 < (1613668529453638342836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105333010652 : Int)-1) * 1613668529453638342836 < (154589146769090414291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461977843369245400579 rfl
  have hInt4 : (154589146769090414291 : Int) * 1099511627776 ≤ (105333010652 : Int) * 1613668529453638342836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1151690686084392942256 rfl
  have hBridge5 : (rup q11EdgeS004G005082P02AtanRatio) = N3.frac (105333010652) 1099511627776 := root129_rup_cert (105333010652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P02AtanUp = N3.frac (26333252663) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105333010652 : Int) * 274877906944 = (26333252663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P02AtanRatio) = q11EdgeS004G005082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P02AtanH0 : Rat := ((810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G005082P02AtanH1 : Rat := ((223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G005082P02AtanH2 : Rat := ((110586840558922871874824676654328717946713990462760093535324236647912903463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G005082P02AtanH3 : Rat := ((13060328174357552421057768900503117162055271185485 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G005082P02AtanH4 : Rat := ((1199848057051426164252157 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G005082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P02AtanP1 : Rat := ((11095043132803679443801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082P02AtanP2 : Rat := ((123099982118774085611193630697852284717327601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082P02AtanP3 : Rat := ((1365799611255160151981183317240326812962457884535965270878785651401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082P02AtanP4 : Rat := ((15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082P02AtanP5 : Rat := ((168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082P02AtanP6 : Rat := ((1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082P02AtanH6_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 6 0 = q11EdgeS004G005082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P02AtanH5_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 5 1 = q11EdgeS004G005082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11095043132803679443801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH6)) = q11EdgeS004G005082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P02AtanDown ^ 2) 5 0 q11EdgeS004G005082P02AtanH6 q11EdgeS004G005082P02AtanH5 q11EdgeS004G005082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e02ada6b46a46e66 : q11EdgeS004G005082P02AtanH4 = N3.frac (1199848057051426164252157) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanH4_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 4 2 = q11EdgeS004G005082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH4 = N3.frac (1199848057051426164252157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e02ada6b46a46e66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11095043132803679443801 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1008640284800334494891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH5) = N3.frac (-1008640284800334494891) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1008640284800334494891 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199848057051426164252157 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH5)) = N3.frac (1199848057051426164252157) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199848057051426164252157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199848057051426164252157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH5)) = q11EdgeS004G005082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P02AtanDown ^ 2) 4 1 q11EdgeS004G005082P02AtanH5 q11EdgeS004G005082P02AtanH4 q11EdgeS004G005082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa86c2f4cf2eae33 : q11EdgeS004G005082P02AtanH3 = N3.frac (13060328174357552421057768900503117162055271185485) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanH3_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 3 3 = q11EdgeS004G005082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH3 = N3.frac (13060328174357552421057768900503117162055271185485) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa86c2f4cf2eae33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P02AtanH4 = N3.frac (1199848057051426164252157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e02ada6b46a46e66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-11095043132803679443801 : Int) * (1199848057051426164252157 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-13312365945796263253627799134775716406874528757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH4) = N3.frac (-13312365945796263253627799134775716406874528757) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-13312365945796263253627799134775716406874528757 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13060328174357552421057768900503117162055271185485 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH4)) = N3.frac (13060328174357552421057768900503117162055271185485) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13060328174357552421057768900503117162055271185485 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13060328174357552421057768900503117162055271185485 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH4)) = q11EdgeS004G005082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P02AtanDown ^ 2) 3 2 q11EdgeS004G005082P02AtanH4 q11EdgeS004G005082P02AtanH3 q11EdgeS004G005082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc5879b39f350751 : q11EdgeS004G005082P02AtanH2 = N3.frac (110586840558922871874824676654328717946713990462760093535324236647912903463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanH2_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 2 4 = q11EdgeS004G005082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH2 = N3.frac (110586840558922871874824676654328717946713990462760093535324236647912903463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc5879b39f350751
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P02AtanH3 = N3.frac (13060328174357552421057768900503117162055271185485) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa86c2f4cf2eae33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-11095043132803679443801 : Int) * (13060328174357552421057768900503117162055271185485 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-144904904423068177784613178495029710083499008080780165267390806704428485 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH3) = N3.frac (-144904904423068177784613178495029710083499008080780165267390806704428485) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-144904904423068177784613178495029710083499008080780165267390806704428485 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110586840558922871874824676654328717946713990462760093535324236647912903463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH3)) = N3.frac (110586840558922871874824676654328717946713990462760093535324236647912903463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110586840558922871874824676654328717946713990462760093535324236647912903463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110586840558922871874824676654328717946713990462760093535324236647912903463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH3)) = q11EdgeS004G005082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P02AtanDown ^ 2) 2 3 q11EdgeS004G005082P02AtanH3 q11EdgeS004G005082P02AtanH2 q11EdgeS004G005082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_99c78cbb1c46fdb8 : q11EdgeS004G005082P02AtanH1 = N3.frac (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanH1_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 1 5 = q11EdgeS004G005082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH1 = N3.frac (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99c78cbb1c46fdb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P02AtanH2 = N3.frac (110586840558922871874824676654328717946713990462760093535324236647912903463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc5879b39f350751
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11095043132803679443801 : Int) * (110586840558922871874824676654328717946713990462760093535324236647912903463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1226965765921732621424594494053747262352994775430596384153513021789336879956726709038634846782863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH2) = N3.frac (-1226965765921732621424594494053747262352994775430596384153513021789336879956726709038634846782863) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1226965765921732621424594494053747262352994775430596384153513021789336879956726709038634846782863 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH2)) = N3.frac (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH2)) = q11EdgeS004G005082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P02AtanDown ^ 2) 1 4 q11EdgeS004G005082P02AtanH2 q11EdgeS004G005082P02AtanH1 q11EdgeS004G005082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_378c0fe15fe39829 : q11EdgeS004G005082P02AtanH0 = N3.frac (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanH0_exact : hsum (-q11EdgeS004G005082P02AtanDown ^ 2) 0 6 = q11EdgeS004G005082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge8 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (-11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P02AtanH0 = N3.frac (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378c0fe15fe39829
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P02AtanH1 = N3.frac (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99c78cbb1c46fdb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11095043132803679443801 : Int) * (223051673005773826030052684653749224770930980072017944460285855799543734327010531043372384281557617 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2474767932843082729340261698831178611858294068927308301762091227673003924000975433097947900981567754764861904612494982217 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH1) = N3.frac (-2474767932843082729340261698831178611858294068927308301762091227673003924000975433097947900981567754764861904612494982217) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2474767932843082729340261698831178611858294068927308301762091227673003924000975433097947900981567754764861904612494982217 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH1)) = N3.frac (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P02AtanDown ^ 2)) * q11EdgeS004G005082P02AtanH1)) = q11EdgeS004G005082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P02AtanDown ^ 2) 0 5 q11EdgeS004G005082P02AtanH1 q11EdgeS004G005082P02AtanH0 q11EdgeS004G005082P02AtanH1_exact hBridge33
theorem q11EdgeS004G005082P02AtanP0_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b81732c766158625 : q11EdgeS004G005082P02AtanP1 = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanP1_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP1 = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b81732c766158625
  have hBridge2 : q11EdgeS004G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge10 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11095043132803679443801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02AtanP0 * (q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11095043132803679443801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11095043132803679443801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P02AtanP0 * (q11EdgeS004G005082P02AtanDown ^ 2)) = q11EdgeS004G005082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02AtanDown ^ 2) 0 q11EdgeS004G005082P02AtanP0 q11EdgeS004G005082P02AtanP1 q11EdgeS004G005082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df8d0bda66a2d5a7 : q11EdgeS004G005082P02AtanP2 = N3.frac (123099982118774085611193630697852284717327601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanP2_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP2 = N3.frac (123099982118774085611193630697852284717327601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df8d0bda66a2d5a7
  have hBridge2 : q11EdgeS004G005082P02AtanP1 = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b81732c766158625
  have hBridge3 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge10 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11095043132803679443801 : Int) * (11095043132803679443801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123099982118774085611193630697852284717327601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02AtanP1 * (q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (123099982118774085611193630697852284717327601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123099982118774085611193630697852284717327601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123099982118774085611193630697852284717327601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P02AtanP1 * (q11EdgeS004G005082P02AtanDown ^ 2)) = q11EdgeS004G005082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02AtanDown ^ 2) 1 q11EdgeS004G005082P02AtanP1 q11EdgeS004G005082P02AtanP2 q11EdgeS004G005082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7ee0b3cdf11ff9ac : q11EdgeS004G005082P02AtanP3 = N3.frac (1365799611255160151981183317240326812962457884535965270878785651401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanP3_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP3 = N3.frac (1365799611255160151981183317240326812962457884535965270878785651401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ee0b3cdf11ff9ac
  have hBridge2 : q11EdgeS004G005082P02AtanP2 = N3.frac (123099982118774085611193630697852284717327601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df8d0bda66a2d5a7
  have hBridge3 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge10 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123099982118774085611193630697852284717327601 : Int) * (11095043132803679443801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1365799611255160151981183317240326812962457884535965270878785651401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02AtanP2 * (q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (1365799611255160151981183317240326812962457884535965270878785651401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1365799611255160151981183317240326812962457884535965270878785651401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1365799611255160151981183317240326812962457884535965270878785651401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P02AtanP2 * (q11EdgeS004G005082P02AtanDown ^ 2)) = q11EdgeS004G005082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02AtanDown ^ 2) 2 q11EdgeS004G005082P02AtanP2 q11EdgeS004G005082P02AtanP3 q11EdgeS004G005082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e48bb33f96acf068 : q11EdgeS004G005082P02AtanP4 = N3.frac (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanP4_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP4 = N3.frac (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e48bb33f96acf068
  have hBridge2 : q11EdgeS004G005082P02AtanP3 = N3.frac (1365799611255160151981183317240326812962457884535965270878785651401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ee0b3cdf11ff9ac
  have hBridge3 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge10 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1365799611255160151981183317240326812962457884535965270878785651401 : Int) * (11095043132803679443801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02AtanP3 * (q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P02AtanP3 * (q11EdgeS004G005082P02AtanDown ^ 2)) = q11EdgeS004G005082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02AtanDown ^ 2) 3 q11EdgeS004G005082P02AtanP3 q11EdgeS004G005082P02AtanP4 q11EdgeS004G005082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2759dd500e3bce4e : q11EdgeS004G005082P02AtanP5 = N3.frac (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanP5_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP5 = N3.frac (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2759dd500e3bce4e
  have hBridge2 : q11EdgeS004G005082P02AtanP4 = N3.frac (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e48bb33f96acf068
  have hBridge3 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge10 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15153605597642499615716073287615681236212092912949145595391941993957325982740255156415201 : Int) * (11095043132803679443801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02AtanP4 * (q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P02AtanP4 * (q11EdgeS004G005082P02AtanDown ^ 2)) = q11EdgeS004G005082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02AtanDown ^ 2) 4 q11EdgeS004G005082P02AtanP4 q11EdgeS004G005082P02AtanP5 q11EdgeS004G005082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14fcc9070e8f9c92 : q11EdgeS004G005082P02AtanP6 = N3.frac (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanP6_exact : (q11EdgeS004G005082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P02AtanP6 = N3.frac (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14fcc9070e8f9c92
  have hBridge2 : q11EdgeS004G005082P02AtanP5 = N3.frac (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2759dd500e3bce4e
  have hBridge3 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105333010651 : Int) * (105333010651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11095043132803679443801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P02AtanDown ^ 2) = (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanDown) := pow_two q11EdgeS004G005082P02AtanDown
  have hBridge10 : (q11EdgeS004G005082P02AtanDown ^ 2) = N3.frac (11095043132803679443801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168129907723338812070956302479767074773462975366526938635770520110901380076188297161849995585410122996701619001 : Int) * (11095043132803679443801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P02AtanP5 * (q11EdgeS004G005082P02AtanDown ^ 2)) = N3.frac (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P02AtanP5 * (q11EdgeS004G005082P02AtanDown ^ 2)) = q11EdgeS004G005082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P02AtanDown ^ 2) 5 q11EdgeS004G005082P02AtanP5 q11EdgeS004G005082P02AtanP6 q11EdgeS004G005082P02AtanP5_exact hBridge19
def q11EdgeS004G005082P02AtanSeries : QI := ⟨((1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759 : Rat) / (4095 * 2 ^ 520)), ((1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G005082P02AtanShifted : QI := ⟨((456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559 : Rat) / (390529632568359375 * 2 ^ 520)), ((456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G005082P02AtanPositive : QI := ⟨((1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807 : Rat) / (390529632568359375 * 2 ^ 520)), ((1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G005082P02AtanValue : QI := ⟨((1352739398911 : Rat) / 1099511627776), ((1352739398913 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c185cde10ff2d303 : q11EdgeS004G005082P02AtanSeries.lo = N3.frac (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9c9776050f6bb0a : q11EdgeS004G005082P02AtanSeries.hi = N3.frac (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanSeries_exact : atser q11EdgeS004G005082P02AtanRatio = q11EdgeS004G005082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P02AtanRatio q11EdgeS004G005082P02AtanDown q11EdgeS004G005082P02AtanUp q11EdgeS004G005082P02AtanH0 q11EdgeS004G005082P02AtanP6 q11EdgeS004G005082P02AtanSeries
    q11EdgeS004G005082P02AtanDown_exact q11EdgeS004G005082P02AtanUp_exact q11EdgeS004G005082P02AtanH0_exact q11EdgeS004G005082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P02AtanDown = N3.frac (105333010651) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P02AtanUp = N3.frac (26333252663) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G005082P02AtanH0 = N3.frac (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378c0fe15fe39829
  have hBridge7 : q11EdgeS004G005082P02AtanP6 = N3.frac (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14fcc9070e8f9c92
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105333010651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105333010651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (105333010651 : Int) * (810933943664533123012274277482117561801999030672278098239895606082630997011304000875240338382261849147544637266802965431223 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (85418113725273701417194179673757218599324114650894744612336948228629871194294433491590603885003631465729274547722088286485397066956173 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanH0) = N3.frac (85418113725273701417194179673757218599324114650894744612336948228629871194294433491590603885003631465729274547722088286485397066956173) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105333010651 : Int) * (1865408578104746593702308811172116478048155560406639395321028092840403544669436309140753199601315815886106269590789907648279893262801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) = N3.frac (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) / (13 : Rat)) = N3.frac (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((85418113725273701417194179673757218599324114650894744612336948228629871194294433491590603885003631465729274547722088286485397066956173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanH0) - ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) / (13 : Rat))) = N3.frac (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((85418113725273701417194179673757218599324114650894744612336948228629871194294433491590603885003631465729274547722088286485397066956173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (196489101625974038348101263530483692776458977335217421318466051667428443413803889024889085431767727788345986697724550753819572358879760875093451 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1342434120888469392042272707048181332320768873327358888271150803810570004785292588997478571785088951707423115168116402244265761427887162761583269961172931954889 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanH0) + ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) / (13 : Rat))) = N3.frac (1342434120888469392042272707048181332320768873327358888271150803810570004785292588997478571785088951707423115168116402244265761427887162761583269961172931954889) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26333252663 : Int) * 1099511627776 - (105333010651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G005082P02AtanUp - q11EdgeS004G005082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1342434120888469392042272707048181332320768873327358888271150803810570004785292588997478571785088951707423115168116402244265761427887162761583269961172931954889 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanH0) + ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P02AtanUp - q11EdgeS004G005082P02AtanDown)) = N3.frac (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082P02AtanSeries.lo = N3.frac (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c185cde10ff2d303
  have hBridge52 : q11EdgeS004G005082P02AtanSeries.hi = N3.frac (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c9776050f6bb0a
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanH0) - ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) / (13 : Rat))) = q11EdgeS004G005082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanH0) + ((q11EdgeS004G005082P02AtanDown * q11EdgeS004G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P02AtanUp - q11EdgeS004G005082P02AtanDown)) = q11EdgeS004G005082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_65a33028455b5f86 : q11EdgeS004G005082P02AtanShifted.lo = N3.frac (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ead2321d28f20e7 : q11EdgeS004G005082P02AtanShifted.hi = N3.frac (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanShifted_exact : atanS q11EdgeS004G005082P02AtanReduced = q11EdgeS004G005082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P02AtanReduced q11EdgeS004G005082P02AtanRatio q11EdgeS004G005082P02AtanIndex q11EdgeS004G005082P02AtanSeries q11EdgeS004G005082P02AtanShifted
    q11EdgeS004G005082P02AtanIndex_exact q11EdgeS004G005082P02AtanRatio_exact q11EdgeS004G005082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P02AtanSeries.lo = N3.frac (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c185cde10ff2d303
  have hBridge9 : q11EdgeS004G005082P02AtanSeries.hi = N3.frac (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c9776050f6bb0a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1342434120888345603908248343404022028524744668600909719115429616835139371172742109078127875335003271583601101499609744272646194960912256430997175711821623080759 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082P02AtanSeries.lo) = N3.frac (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1342434120901252952355816695235688972976771889349399397665363860673338252534958486267945511999481605199468114790015893527207921548644022221989955489502190225609 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082P02AtanSeries.hi) = N3.frac (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P02AtanShifted.lo = N3.frac (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65a33028455b5f86
  have hBridge21 : q11EdgeS004G005082P02AtanShifted.hi = N3.frac (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ead2321d28f20e7
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082P02AtanSeries.lo) = q11EdgeS004G005082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082P02AtanSeries.hi) = q11EdgeS004G005082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_78a9616099b57546 : q11EdgeS004G005082P02AtanPositive.lo = N3.frac (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e39c3fe444aa88d7 : q11EdgeS004G005082P02AtanPositive.hi = N3.frac (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P02AtanPositive_exact : atanP q11EdgeS004G005082P02AtanMagnitude = q11EdgeS004G005082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P02AtanMagnitude q11EdgeS004G005082P02AtanReduced q11EdgeS004G005082P02AtanShifted q11EdgeS004G005082P02AtanPositive
    q11EdgeS004G005082P02AtanReduced_exact q11EdgeS004G005082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P02AtanMagnitude = N3.frac (370593233590909585709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (370593233590909585709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239297638500909585708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P02AtanShifted.lo = N3.frac (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65a33028455b5f86
  have hBridge24 : q11EdgeS004G005082P02AtanShifted.hi = N3.frac (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ead2321d28f20e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (456406989385501846104906201961592526217668138474408095851674509422651312721621324920521259342283331886115838230064122166785351833553725607024998781286320392972045714712261753 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P02AtanShifted.hi) = N3.frac (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (456406989384270905431490093043411889693956161038272996080684845212113810717599994558660751758618272305378829656635509871902219377453273193022123041374343883757406943097031559 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P02AtanShifted.lo) = N3.frac (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P02AtanPositive.lo = N3.frac (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a9616099b57546
  have hBridge46 : q11EdgeS004G005082P02AtanPositive.hi = N3.frac (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e39c3fe444aa88d7
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P02AtanShifted.hi) = q11EdgeS004G005082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P02AtanShifted.lo) = q11EdgeS004G005082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P02AtanValue_exact : atanI q11EdgeS004G005082P02AtanArgument = q11EdgeS004G005082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P02AtanArgument q11EdgeS004G005082P02AtanMagnitude q11EdgeS004G005082P02AtanPositive q11EdgeS004G005082P02AtanValue
    q11EdgeS004G005082P02AtanMagnitude_exact q11EdgeS004G005082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P02AtanArgument = N3.frac (370593233590909585709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (370593233590909585709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370593233590909585709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P02AtanPositive.lo = N3.frac (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a9616099b57546
  have hBridge10 : q11EdgeS004G005082P02AtanPositive.hi = N3.frac (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e39c3fe444aa88d7
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1352739398911 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 645542185734477926680334952476360688377383715691858625874028834515717954505670987611056396430756975578907285722573948276164907633291960443044650215155415570268836105899999232 rfl
  have hInt13 : (1649172372292725147529000036935261878957734844610312500319942065729404792204260643498442917721342790976309327769740704597780940480967373975438980489496856347344765170028284807 : Int) * 1099511627776 < ((1352739398911 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 694911268198992169090066228374541164455331202162776405419378980719648835122043242613642706376700776774380811427661900802109558922248108012293381832694056429731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P02AtanPositive.lo) = N3.frac (1352739398911) 1099511627776 := root129_rdn_cert (1352739398911 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1352739398913 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 658522322693660153580591511259475243726993714114797992958899264633743836810444515691416592798060257399153538263668433308422962379897592522283983661963630583028829858494939135 rfl
  have hInt17 : (1649172372293956088209118413123109865960298827950702109355095304529215469364749012936480259253146421708169831857206605654430513422819005634833228562186533198836094101882762361 : Int) * 1099511627776 ≤ (1352739398913 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 681931131239809942189809669591426609105721203739837038334508550601622952817269714533282510009397494954134558886567415769851504175642475933054048385885841416971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS004G005082P02AtanPositive.hi) = N3.frac (1352739398913) 1099511627776 := root129_rup_cert (1352739398913 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P02AtanValue.lo = N3.frac (1352739398911) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P02AtanValue.hi = N3.frac (1352739398913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1352739398911 : Int) * 1099511627776 = (1352739398911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P02AtanPositive.lo) = q11EdgeS004G005082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1352739398913 : Int) * 1099511627776 = (1352739398913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P02AtanPositive.hi) = q11EdgeS004G005082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P02 : EV := ⟨⟨((61771799449 : Rat) / 1099511627776), ((61771799453 : Rat) / 1099511627776)⟩, ⟨((328166398885 : Rat) / 549755813888), ((1312665595543 : Rat) / 2199023255552)⟩, ⟨((1352739398911 : Rat) / 1099511627776), ((1352739398913 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P02AtU_exact : edge q11EdgeS004G005082P02U q11EdgeS004G005082Y = q11EdgeS004G005082P02 := by
  refine q11Edge082_exact q11EdgeS004G005082P02U q11EdgeS004G005082Y q11EdgeS004G005082P02LogArgument q11EdgeS004G005082P02AtanArgument q11EdgeS004G005082P02LogValue q11EdgeS004G005082P02AtanValue q11EdgeS004G005082P02
    q11EdgeS004G005082P02LogArgument_exact q11EdgeS004G005082P02AtanArgument_exact q11EdgeS004G005082P02LogValue_exact q11EdgeS004G005082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P02U = N3.frac (370593233590909585709) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (370593233590909585709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370593233590909585709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P02LogValue.lo = N3.frac (328166398885) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G005082P02LogValue.hi = N3.frac (1312665595543) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (328166398885 : Int) * (549755813888 : Int) = (328166398885 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) = N3.frac (328166398885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1312665595543 : Int) * (2199023255552 : Int) = (1312665595543 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) = N3.frac (1312665595543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P02AtanValue.lo = N3.frac (1352739398911) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P02AtanValue.hi = N3.frac (1352739398913) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((328166398885 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-221589415003 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) - (1 : Rat)) = N3.frac (-221589415003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (370593233590909585709 : Int) * (-221589415003 : Int) * (118987016307376130221974487040000 : Int) = (-82119537835479784115922398992127 : Int) * 216436121822655205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) - (1 : Rat))) = N3.frac (-82119537835479784115922398992127) (118987016307376130221974487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1352739398911 : Int) * (371834425960550406943670272 : Int) = (277513631846419754604671875 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.lo) = N3.frac (277513631846419754604671875) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82119537835479784115922398992127 : Int) * 371834425960550406943670272 + (277513631846419754604671875 : Int) * 118987016307376130221974487040000) * (118987016307376130221974487040000 : Int) = (6684824355374537357572601007873 : Int) * 118987016307376130221974487040000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.lo)) = N3.frac (6684824355374537357572601007873) (118987016307376130221974487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1312665595543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-886357660009 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) - (1 : Rat)) = N3.frac (-886357660009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (370593233590909585709 : Int) * (-886357660009 : Int) * (475948065229504520887897948160000 : Int) = (-328478151340807356762916867211381 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) - (1 : Rat))) = N3.frac (-328478151340807356762916867211381) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1352739398913 : Int) * (371834425960550406943670272 : Int) = (277513631846830053339328125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.hi) = N3.frac (277513631846830053339328125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-328478151340807356762916867211381 : Int) * 371834425960550406943670272 + (277513631846830053339328125 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (26739297423135111511423132788619 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.hi)) = N3.frac (26739297423135111511423132788619) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118987016307376130221974487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (61771799449 : Int) * 118987016307376130221974487040000 ≤ (6684824355374537357572601007873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376608686056428035090780520448 rfl
  have hInt80 : (6684824355374537357572601007873 : Int) * 1099511627776 < ((61771799449 : Int)+1) * 118987016307376130221974487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118610407621319702186883706519551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.lo))) = N3.frac (61771799449) 1099511627776 := root129_rdn_cert (61771799449 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((61771799453 : Int)-1) * 475948065229504520887897948160000 < (26739297423135111511423132788619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373521081489547323134062408761343 rfl
  have hInt84 : (26739297423135111511423132788619 : Int) * 1099511627776 ≤ (61771799453 : Int) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102426983739957197753835539398656 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.hi))) = N3.frac (61771799453) 1099511627776 := root129_rup_cert (61771799453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P02.g.lo = N3.frac (61771799449) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (61771799449 : Int) * 1099511627776 = (61771799449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.lo))) = q11EdgeS004G005082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P02.g.hi = N3.frac (61771799453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61771799453 : Int) * 1099511627776 = (61771799453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P02AtanValue.hi))) = q11EdgeS004G005082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P02.l.lo = N3.frac (328166398885) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (328166398885 : Int) * 549755813888 = (328166398885 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.lo) = q11EdgeS004G005082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P02.l.hi = N3.frac (1312665595543) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1312665595543 : Int) * 2199023255552 = (1312665595543 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P02LogValue.hi) = q11EdgeS004G005082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P02.a.lo = N3.frac (1352739398911) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1352739398911 : Int) * 1099511627776 = (1352739398911 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P02AtanValue.lo = q11EdgeS004G005082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P02.a.hi = N3.frac (1352739398913) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1352739398913 : Int) * 1099511627776 = (1352739398913 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P02AtanValue.hi = q11EdgeS004G005082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P02_exact : edge (q11EdgeS004G005082X - pinnedEdge 2) q11EdgeS004G005082Y = q11EdgeS004G005082P02 := by
  rw [q11EdgeS004G005082P02U_exact]
  exact q11EdgeS004G005082P02AtU_exact

end Li2Lean.P0.Q11Data
end
