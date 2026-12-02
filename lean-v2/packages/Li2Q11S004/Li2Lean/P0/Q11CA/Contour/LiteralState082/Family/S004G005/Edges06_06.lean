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
def q11EdgeS004G005082P06U : Rat := ((262375172679581983209 : Rat) / 216436121822655205000)
def q11EdgeS004G005082P06LogArgument : Rat := ((86079264528677696035056645798277557937681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082P06AtanArgument : Rat := ((262375172679581983209 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082P06U_exact : q11EdgeS004G005082X - pinnedEdge 6 = q11EdgeS004G005082P06U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (32 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (262375172679581983209 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 6) = N3.frac (262375172679581983209) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P06U = N3.frac (262375172679581983209) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (262375172679581983209 : Int) * 216436121822655205000 = (262375172679581983209 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 6) = q11EdgeS004G005082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P06LogArgument_exact : q11EdgeS004G005082P06U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P06LogArgument := by
  have hBridge1 : q11EdgeS004G005082P06U = N3.frac (262375172679581983209) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262375172679581983209 : Int) * (262375172679581983209 : Int) * (46844594829631244658081196313592025000000 : Int) = (68840731238640463926956645798277557937681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082P06U * q11EdgeS004G005082P06U) = N3.frac (68840731238640463926956645798277557937681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06U ^ 2) = (q11EdgeS004G005082P06U * q11EdgeS004G005082P06U) := pow_two q11EdgeS004G005082P06U
  have hBridge8 : (q11EdgeS004G005082P06U ^ 2) = N3.frac (68840731238640463926956645798277557937681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68840731238640463926956645798277557937681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (86079264528677696035056645798277557937681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P06U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P06LogArgument = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86079264528677696035056645798277557937681 : Int) * 46844594829631244658081196313592025000000 = (86079264528677696035056645798277557937681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P06U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P06AtanArgument_exact : q11EdgeS004G005082P06U / q11EdgeS004G005082Y = q11EdgeS004G005082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P06U = N3.frac (262375172679581983209) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (262375172679581983209 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (262375172679581983209 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P06U / q11EdgeS004G005082Y) = N3.frac (262375172679581983209) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P06AtanArgument = N3.frac (262375172679581983209) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (262375172679581983209 : Int) * 131295595090000000000 = (262375172679581983209 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P06U / q11EdgeS004G005082Y) = q11EdgeS004G005082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P06LogK : Int := 1
def q11EdgeS004G005082P06LogDown : Rat := ((505101776437 : Rat) / 549755813888)
def q11EdgeS004G005082P06LogUp : Rat := ((1010203552875 : Rat) / 1099511627776)
def q11EdgeS004G005082P06LogY : Rat := ((-44654037451 : Rat) / 1054857590325)
theorem q11EdgeS004G005082P06LogK_exact : logRed q11EdgeS004G005082P06LogArgument = q11EdgeS004G005082P06LogK := by
  have hBridge1 : q11EdgeS004G005082P06LogArgument = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7071418159069737101954411090906278027279 : Int) * 86079264528677696035056645798277557937681 + (12994081313356309615130178039336156370412 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P06LogArgument.num = (86079264528677696035056645798277557937681 : Int) ∧ q11EdgeS004G005082P06LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-7071418159069737101954411090906278027279) (12994081313356309615130178039336156370412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 86079264528677696035056645798277557937681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (86079264528677696035056645798277557937681 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 86079264528677696035056645798277557937681 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86079264528677696035056645798277557937681 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (86079264528677696035056645798277557937681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P06LogArgument / pow2z (0 : Int)) = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt41 : (4 : Int) * 46844594829631244658081196313592025000000 < (86079264528677696035056645798277557937681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70859414267508109472845152140464573813042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 86079264528677696035056645798277557937681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G005082P06LogDown_exact : rdn (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK) = q11EdgeS004G005082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogArgument = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93689189659262489316162392627184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86079264528677696035056645798277557937681 : Int) * 1 * (93689189659262489316162392627184050000000 : Int) = (86079264528677696035056645798277557937681 : Int) * 46844594829631244658081196313592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK) = N3.frac (86079264528677696035056645798277557937681) (93689189659262489316162392627184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (93689189659262489316162392627184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1010203552874 : Int) * 93689189659262489316162392627184050000000 ≤ (86079264528677696035056645798277557937681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14322830625758078904958441205326176627456 rfl
  have hInt18 : (86079264528677696035056645798277557937681 : Int) * 1099511627776 < ((1010203552874 : Int)+1) * 93689189659262489316162392627184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79366359033504410411203951421857873372543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK)) = N3.frac (1010203552874) 1099511627776 := root129_rdn_cert (1010203552874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P06LogDown = N3.frac (505101776437) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010203552874 : Int) * 549755813888 = (505101776437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK)) = q11EdgeS004G005082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P06LogUp_exact : rup (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK) = q11EdgeS004G005082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogArgument = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93689189659262489316162392627184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86079264528677696035056645798277557937681 : Int) * 1 * (93689189659262489316162392627184050000000 : Int) = (86079264528677696035056645798277557937681 : Int) * 46844594829631244658081196313592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK) = N3.frac (86079264528677696035056645798277557937681) (93689189659262489316162392627184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (93689189659262489316162392627184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1010203552875 : Int)-1) * 93689189659262489316162392627184050000000 < (86079264528677696035056645798277557937681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14322830625758078904958441205326176627455 rfl
  have hInt18 : (86079264528677696035056645798277557937681 : Int) * 1099511627776 ≤ (1010203552875 : Int) * 93689189659262489316162392627184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79366359033504410411203951421857873372544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK)) = N3.frac (1010203552875) 1099511627776 := root129_rup_cert (1010203552875 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P06LogUp = N3.frac (1010203552875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010203552875 : Int) * 1099511627776 = (1010203552875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P06LogArgument / pow2z q11EdgeS004G005082P06LogK)) = q11EdgeS004G005082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P06LogY_exact : logCoordinate q11EdgeS004G005082P06LogDown = q11EdgeS004G005082P06LogY := by
  have hBridge1 : q11EdgeS004G005082P06LogDown = N3.frac (505101776437) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((505101776437 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-44654037451 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P06LogDown - (1 : Rat)) = N3.frac (-44654037451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((505101776437 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1054857590325 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P06LogDown + (1 : Rat)) = N3.frac (1054857590325) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-44654037451 : Int) * 549755813888 * (1054857590325 : Int) = (-44654037451 : Int) * 549755813888 * (1054857590325 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P06LogDown - (1 : Rat)) / (q11EdgeS004G005082P06LogDown + (1 : Rat))) = N3.frac (-44654037451) (1054857590325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P06LogDown = ((q11EdgeS004G005082P06LogDown - (1 : Rat)) / (q11EdgeS004G005082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P06LogDown = N3.frac (-44654037451) (1054857590325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt23 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-44654037451 : Int) * 1054857590325 = (-44654037451 : Int) * 1054857590325 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P06LogDown = q11EdgeS004G005082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P06LogH0 : Rat := ((18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876 : Rat) / 18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875)
def q11EdgeS004G005082P06LogH1 : Rat := ((5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601 : Rat) / 16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875)
def q11EdgeS004G005082P06LogH2 : Rat := ((3034883225645861412088438661923282957525982798068797668231958554441356576 : Rat) / 15154990851611643974565823152163943177791230795536511253839871020263671875)
def q11EdgeS004G005082P06LogH3 : Rat := ((1948389331961952199586317893005833077674858524801 : Rat) / 13619714819906756570747186655049670378343348046875)
def q11EdgeS004G005082P06LogH4 : Rat := ((1361990638008333184984276 : Rat) / 12239969894528920869661875)
def q11EdgeS004G005082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P06LogP1 : Rat := ((1993983060675310577401 : Rat) / 1112724535866265533605625)
def q11EdgeS004G005082P06LogP2 : Rat := ((3975968446260079303608870030069672011914801 : Rat) / 1238155892718796051886107877731788216213031640625)
def q11EdgeS004G005082P06LogP3 : Rat := ((7928013731622132032824734699236772614585745795895933614928012201 : Rat) / 1377726441055603997687802104742176652526475526866955568530897365478515625)
def q11EdgeS004G005082P06LogP4 : Rat := ((15808325085655789125280683574709848997332111022850353578901710673872316172506482869601 : Rat) / 1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625)
def q11EdgeS004G005082P06LogP5 : Rat := ((31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001 : Rat) / 1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625)
def q11EdgeS004G005082P06LogP6 : Rat := ((62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401 : Rat) / 1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625)
theorem q11EdgeS004G005082P06LogH6_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 6 0 = q11EdgeS004G005082P06LogH6 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P06LogH5_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 5 1 = q11EdgeS004G005082P06LogH5 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1993983060675310577401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1112724535866265533605625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH6)) = q11EdgeS004G005082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 5 0 q11EdgeS004G005082P06LogH6 q11EdgeS004G005082P06LogH5 q11EdgeS004G005082P06LogH6_exact hBridge32
theorem q11EdgeS004G005082P06LogH4_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 4 2 = q11EdgeS004G005082P06LogH4 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH4 = N3.frac (1361990638008333184984276) (12239969894528920869661875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12239969894528920869661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1993983060675310577401 : Int) * (1 : Int) * (12239969894528920869661875 : Int) = (1993983060675310577401 : Int) * 1112724535866265533605625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH5) = N3.frac (1993983060675310577401) (12239969894528920869661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12239969894528920869661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12239969894528920869661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12239969894528920869661875 + (1993983060675310577401 : Int) * 9) * (12239969894528920869661875 : Int) = (1361990638008333184984276 : Int) * 9 * 12239969894528920869661875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH5)) = N3.frac (1361990638008333184984276) (12239969894528920869661875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12239969894528920869661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12239969894528920869661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1361990638008333184984276 : Int) * 12239969894528920869661875 = (1361990638008333184984276 : Int) * 12239969894528920869661875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH5)) = q11EdgeS004G005082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 4 1 q11EdgeS004G005082P06LogH5 q11EdgeS004G005082P06LogH4 q11EdgeS004G005082P06LogH5_exact hBridge32
theorem q11EdgeS004G005082P06LogH3_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 3 3 = q11EdgeS004G005082P06LogH3 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH3 = N3.frac (1948389331961952199586317893005833077674858524801) (13619714819906756570747186655049670378343348046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P06LogH4 = N3.frac (1361990638008333184984276) (12239969894528920869661875) := rfl
  have hInt19 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12239969894528920869661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13619714819906756570747186655049670378343348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1993983060675310577401 : Int) * (1361990638008333184984276 : Int) * (13619714819906756570747186655049670378343348046875 : Int) = (2715786260986975193862656570165880768665946676 : Int) * 1112724535866265533605625 * 12239969894528920869661875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH4) = N3.frac (2715786260986975193862656570165880768665946676) (13619714819906756570747186655049670378343348046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13619714819906756570747186655049670378343348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13619714819906756570747186655049670378343348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13619714819906756570747186655049670378343348046875 + (2715786260986975193862656570165880768665946676 : Int) * 7) * (13619714819906756570747186655049670378343348046875 : Int) = (1948389331961952199586317893005833077674858524801 : Int) * 7 * 13619714819906756570747186655049670378343348046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH4)) = N3.frac (1948389331961952199586317893005833077674858524801) (13619714819906756570747186655049670378343348046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13619714819906756570747186655049670378343348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13619714819906756570747186655049670378343348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1948389331961952199586317893005833077674858524801 : Int) * 13619714819906756570747186655049670378343348046875 = (1948389331961952199586317893005833077674858524801 : Int) * 13619714819906756570747186655049670378343348046875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH4)) = q11EdgeS004G005082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 3 2 q11EdgeS004G005082P06LogH4 q11EdgeS004G005082P06LogH3 q11EdgeS004G005082P06LogH4_exact hBridge32
theorem q11EdgeS004G005082P06LogH2_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 2 4 = q11EdgeS004G005082P06LogH2 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH2 = N3.frac (3034883225645861412088438661923282957525982798068797668231958554441356576) (15154990851611643974565823152163943177791230795536511253839871020263671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P06LogH3 = N3.frac (1948389331961952199586317893005833077674858524801) (13619714819906756570747186655049670378343348046875) := rfl
  have hInt19 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13619714819906756570747186655049670378343348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1993983060675310577401 : Int) * (1948389331961952199586317893005833077674858524801 : Int) * (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) = (3885055323532617175274031490494321967736638961495417463984350388622201 : Int) * 1112724535866265533605625 * 13619714819906756570747186655049670378343348046875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH3) = N3.frac (3885055323532617175274031490494321967736638961495417463984350388622201) (15154990851611643974565823152163943177791230795536511253839871020263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15154990851611643974565823152163943177791230795536511253839871020263671875 + (3885055323532617175274031490494321967736638961495417463984350388622201 : Int) * 5) * (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) = (3034883225645861412088438661923282957525982798068797668231958554441356576 : Int) * 5 * 15154990851611643974565823152163943177791230795536511253839871020263671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH3)) = N3.frac (3034883225645861412088438661923282957525982798068797668231958554441356576) (15154990851611643974565823152163943177791230795536511253839871020263671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3034883225645861412088438661923282957525982798068797668231958554441356576 : Int) * 15154990851611643974565823152163943177791230795536511253839871020263671875 = (3034883225645861412088438661923282957525982798068797668231958554441356576 : Int) * 15154990851611643974565823152163943177791230795536511253839871020263671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH3)) = q11EdgeS004G005082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 2 3 q11EdgeS004G005082P06LogH3 q11EdgeS004G005082P06LogH2 q11EdgeS004G005082P06LogH3_exact hBridge32
theorem q11EdgeS004G005082P06LogH1_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 1 5 = q11EdgeS004G005082P06LogH1 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH1 = N3.frac (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601) (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P06LogH2 = N3.frac (3034883225645861412088438661923282957525982798068797668231958554441356576) (15154990851611643974565823152163943177791230795536511253839871020263671875) := rfl
  have hInt19 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15154990851611643974565823152163943177791230795536511253839871020263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1993983060675310577401 : Int) * (3034883225645861412088438661923282957525982798068797668231958554441356576 : Int) * (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) = (6051505743065493958267541955067561950953493256412957666845858849233719142164496362332288338976 : Int) * 1112724535866265533605625 * 15154990851611643974565823152163943177791230795536511253839871020263671875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH2) = N3.frac (6051505743065493958267541955067561950953493256412957666845858849233719142164496362332288338976) (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 + (6051505743065493958267541955067561950953493256412957666845858849233719142164496362332288338976 : Int) * 3) * (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) = (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601 : Int) * 3 * 16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH2)) = N3.frac (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601) (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601 : Int) * 16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 = (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601 : Int) * 16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH2)) = q11EdgeS004G005082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 1 4 q11EdgeS004G005082P06LogH2 q11EdgeS004G005082P06LogH1 q11EdgeS004G005082P06LogH2_exact hBridge32
theorem q11EdgeS004G005082P06LogH0_exact : hsum (q11EdgeS004G005082P06LogY ^ 2) 0 6 = q11EdgeS004G005082P06LogH0 := by
  have hBridge1 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt2 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge6 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge8 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P06LogH0 = N3.frac (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876) (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P06LogH1 = N3.frac (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601) (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875) := rfl
  have hInt19 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1993983060675310577401 : Int) * (5627161559548754420306278676963287906905498360210201942774346371615154938685060672689389173104601 : Int) * (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) = (11220464829423479280098420686091392420878113064808673545846346225278839595079149255020331727484570876074326041079722001 : Int) * 1112724535866265533605625 * 16863330161417066779044033405024661034863634600861366955322501538297763658628688528981170654296875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH1) = N3.frac (11220464829423479280098420686091392420878113064808673545846346225278839595079149255020331727484570876074326041079722001) (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 + (11220464829423479280098420686091392420878113064808673545846346225278839595079149255020331727484570876074326041079722001 : Int) * 1) * (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) = (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876 : Int) * 1 * 18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH1)) = N3.frac (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876) (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876 : Int) * 18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 = (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876 : Int) * 18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P06LogY ^ 2) * q11EdgeS004G005082P06LogH1)) = q11EdgeS004G005082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 0 5 q11EdgeS004G005082P06LogH1 q11EdgeS004G005082P06LogH0 q11EdgeS004G005082P06LogH1_exact hBridge32
theorem q11EdgeS004G005082P06LogP0_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P06LogP0 := by
  have hBridge1 : q11EdgeS004G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P06LogP1_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P06LogP1 := by
  have hBridge1 : q11EdgeS004G005082P06LogP1 = N3.frac (1993983060675310577401) (1112724535866265533605625) := rfl
  have hBridge2 : q11EdgeS004G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt4 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge8 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge10 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1993983060675310577401 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1 * 1112724535866265533605625 := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogP0 * (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1993983060675310577401 : Int) * 1112724535866265533605625 = (1993983060675310577401 : Int) * 1112724535866265533605625 := rfl
  have hBridge19 : (q11EdgeS004G005082P06LogP0 * (q11EdgeS004G005082P06LogY ^ 2)) = q11EdgeS004G005082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 0 q11EdgeS004G005082P06LogP0 q11EdgeS004G005082P06LogP1 q11EdgeS004G005082P06LogP0_exact hBridge19
theorem q11EdgeS004G005082P06LogP2_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P06LogP2 := by
  have hBridge1 : q11EdgeS004G005082P06LogP2 = N3.frac (3975968446260079303608870030069672011914801) (1238155892718796051886107877731788216213031640625) := rfl
  have hBridge2 : q11EdgeS004G005082P06LogP1 = N3.frac (1993983060675310577401) (1112724535866265533605625) := rfl
  have hBridge3 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt4 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge8 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge10 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge9.trans hBridge8
  have hInt11 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1238155892718796051886107877731788216213031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1993983060675310577401 : Int) * (1993983060675310577401 : Int) * (1238155892718796051886107877731788216213031640625 : Int) = (3975968446260079303608870030069672011914801 : Int) * 1112724535866265533605625 * 1112724535866265533605625 := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogP1 * (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (3975968446260079303608870030069672011914801) (1238155892718796051886107877731788216213031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1238155892718796051886107877731788216213031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238155892718796051886107877731788216213031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3975968446260079303608870030069672011914801 : Int) * 1238155892718796051886107877731788216213031640625 = (3975968446260079303608870030069672011914801 : Int) * 1238155892718796051886107877731788216213031640625 := rfl
  have hBridge19 : (q11EdgeS004G005082P06LogP1 * (q11EdgeS004G005082P06LogY ^ 2)) = q11EdgeS004G005082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 1 q11EdgeS004G005082P06LogP1 q11EdgeS004G005082P06LogP2 q11EdgeS004G005082P06LogP1_exact hBridge19
theorem q11EdgeS004G005082P06LogP3_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P06LogP3 := by
  have hBridge1 : q11EdgeS004G005082P06LogP3 = N3.frac (7928013731622132032824734699236772614585745795895933614928012201) (1377726441055603997687802104742176652526475526866955568530897365478515625) := rfl
  have hBridge2 : q11EdgeS004G005082P06LogP2 = N3.frac (3975968446260079303608870030069672011914801) (1238155892718796051886107877731788216213031640625) := rfl
  have hBridge3 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt4 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge8 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge10 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge9.trans hBridge8
  have hInt11 : (1238155892718796051886107877731788216213031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1377726441055603997687802104742176652526475526866955568530897365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3975968446260079303608870030069672011914801 : Int) * (1993983060675310577401 : Int) * (1377726441055603997687802104742176652526475526866955568530897365478515625 : Int) = (7928013731622132032824734699236772614585745795895933614928012201 : Int) * 1238155892718796051886107877731788216213031640625 * 1112724535866265533605625 := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogP2 * (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (7928013731622132032824734699236772614585745795895933614928012201) (1377726441055603997687802104742176652526475526866955568530897365478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1377726441055603997687802104742176652526475526866955568530897365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1377726441055603997687802104742176652526475526866955568530897365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7928013731622132032824734699236772614585745795895933614928012201 : Int) * 1377726441055603997687802104742176652526475526866955568530897365478515625 = (7928013731622132032824734699236772614585745795895933614928012201 : Int) * 1377726441055603997687802104742176652526475526866955568530897365478515625 := rfl
  have hBridge19 : (q11EdgeS004G005082P06LogP2 * (q11EdgeS004G005082P06LogY ^ 2)) = q11EdgeS004G005082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 2 q11EdgeS004G005082P06LogP2 q11EdgeS004G005082P06LogP3 q11EdgeS004G005082P06LogP2_exact hBridge19
theorem q11EdgeS004G005082P06LogP4_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P06LogP4 := by
  have hBridge1 : q11EdgeS004G005082P06LogP4 = N3.frac (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601) (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625) := rfl
  have hBridge2 : q11EdgeS004G005082P06LogP3 = N3.frac (7928013731622132032824734699236772614585745795895933614928012201) (1377726441055603997687802104742176652526475526866955568530897365478515625) := rfl
  have hBridge3 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt4 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge8 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge10 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge9.trans hBridge8
  have hInt11 : (1377726441055603997687802104742176652526475526866955568530897365478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7928013731622132032824734699236772614585745795895933614928012201 : Int) * (1993983060675310577401 : Int) * (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 : Int) = (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601 : Int) * 1377726441055603997687802104742176652526475526866955568530897365478515625 * 1112724535866265533605625 := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogP3 * (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601) (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601 : Int) * 1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 = (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601 : Int) * 1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 := rfl
  have hBridge19 : (q11EdgeS004G005082P06LogP3 * (q11EdgeS004G005082P06LogY ^ 2)) = q11EdgeS004G005082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 3 q11EdgeS004G005082P06LogP3 q11EdgeS004G005082P06LogP4 q11EdgeS004G005082P06LogP3_exact hBridge19
theorem q11EdgeS004G005082P06LogP5_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P06LogP5 := by
  have hBridge1 : q11EdgeS004G005082P06LogP5 = N3.frac (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001) (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625) := rfl
  have hBridge2 : q11EdgeS004G005082P06LogP4 = N3.frac (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601) (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625) := rfl
  have hBridge3 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt4 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge8 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge10 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge9.trans hBridge8
  have hInt11 : (1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15808325085655789125280683574709848997332111022850353578901710673872316172506482869601 : Int) * (1993983060675310577401 : Int) * (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 : Int) = (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001 : Int) * 1533030014674278798094912127729514639533057690987396995938409230754342150784426229907379150390625 * 1112724535866265533605625 := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogP4 * (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001) (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001 : Int) * 1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 = (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001 : Int) * 1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 := rfl
  have hBridge19 : (q11EdgeS004G005082P06LogP4 * (q11EdgeS004G005082P06LogY ^ 2)) = q11EdgeS004G005082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 4 q11EdgeS004G005082P06LogP4 q11EdgeS004G005082P06LogP5 q11EdgeS004G005082P06LogP4_exact hBridge19
theorem q11EdgeS004G005082P06LogP6_exact : (q11EdgeS004G005082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P06LogP6 := by
  have hBridge1 : q11EdgeS004G005082P06LogP6 = N3.frac (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401) (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625) := rfl
  have hBridge2 : q11EdgeS004G005082P06LogP5 = N3.frac (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001) (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625) := rfl
  have hBridge3 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hInt4 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge8 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge10 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge9.trans hBridge8
  have hInt11 : (1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31521532438446221648078824530123278466867499421032746754739693468907704097541323221169166227145966700487001 : Int) * (1993983060675310577401 : Int) * (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 : Int) = (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401 : Int) * 1705840111547491115765773230253083319062117472734719408536118119004260282079229847604727379405817747318253421783447265625 * 1112724535866265533605625 := rfl
  have hBridge15 : (q11EdgeS004G005082P06LogP5 * (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401) (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401 : Int) * 1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 = (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401 : Int) * 1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 := rfl
  have hBridge19 : (q11EdgeS004G005082P06LogP5 * (q11EdgeS004G005082P06LogY ^ 2)) = q11EdgeS004G005082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06LogY ^ 2) 5 q11EdgeS004G005082P06LogP5 q11EdgeS004G005082P06LogP6 q11EdgeS004G005082P06LogP5_exact hBridge19
def q11EdgeS004G005082P06LogPositive : QI := ⟨((668979072611 : Rat) / 1099511627776), ((668979072613 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P06LogPositive_exact : logPos q11EdgeS004G005082P06LogArgument q11EdgeS004G005082P06LogK = q11EdgeS004G005082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P06LogArgument q11EdgeS004G005082P06LogK q11EdgeS004G005082P06LogDown q11EdgeS004G005082P06LogUp q11EdgeS004G005082P06LogY q11EdgeS004G005082P06LogH0 q11EdgeS004G005082P06LogP6 q11EdgeS004G005082P06LogPositive
    q11EdgeS004G005082P06LogDown_exact q11EdgeS004G005082P06LogUp_exact q11EdgeS004G005082P06LogY_exact q11EdgeS004G005082P06LogH0_exact q11EdgeS004G005082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P06LogDown = N3.frac (505101776437) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G005082P06LogUp = N3.frac (1010203552875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P06LogY = N3.frac (-44654037451) (1054857590325) := rfl
  have hBridge7 : q11EdgeS004G005082P06LogH0 = N3.frac (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876) (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875) := rfl
  have hBridge8 : q11EdgeS004G005082P06LogP6 = N3.frac (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401) (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (505101776437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505101776436 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1054857590325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054857590324 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-44654037451 : Int) * 1 < (0 : Int) * 1054857590325 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44654037450 rfl
  have hBridge16 : q11EdgeS004G005082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082P06LogY) = N3.frac (44654037451) (1054857590325) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44654037451) (1054857590325))
  have hInt18 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-44654037451 : Int) * (18775461691851825752703603953470007902104170313146722167443145655272141942466607472907021505191479791376861965658999643876 : Int) * (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) = (-838400169547767248703952995440921394265825562866536129322898119003770161895891777412106606133682729530252061069394445992834566800076 : Int) * 1054857590325 * 18764241227022402273423505532783916509683292200081913493897299309046863102871528323652001173463995220500787639617919921875 := rfl
  have hBridge22 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0) = N3.frac (-838400169547767248703952995440921394265825562866536129322898119003770161895891777412106606133682729530252061069394445992834566800076) (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-838400169547767248703952995440921394265825562866536129322898119003770161895891777412106606133682729530252061069394445992834566800076 : Int) * (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) = (-1676800339095534497407905990881842788531651125733072258645796238007540323791783554824213212267365459060504122138788891985669133600152 : Int) * 1 * 19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) = N3.frac (-1676800339095534497407905990881842788531651125733072258645796238007540323791783554824213212267365459060504122138788891985669133600152) (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2002256992337592202965163501334028883689499056257773712413342789404849038323213216963422468535359314837458649393403281182010843956862633009254932403564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44654037451 : Int) * (62853401728789082958845927090229213790395478809270505815999580901266870003931796447883835460198488619246865237017255473204864401 : Int) * (2002256992337592202965163501334028883689499056257773712413342789404849038323213216963422468535359314837458649393403281182010843956862633009254932403564453125 : Int) = (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * 1054857590325 * 1898130146383740676682667450316361625967616659816893669952976635140039739300449363682140662550158642275737989100299723609528594076633453369140625 := rfl
  have hBridge32 : ((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) = N3.frac (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851) (2002256992337592202965163501334028883689499056257773712413342789404849038323213216963422468535359314837458649393403281182010843956862633009254932403564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1054857590325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-44654037451 : Int) * (-44654037451 : Int) * (1112724535866265533605625 : Int) = (1993983060675310577401 : Int) * 1054857590325 * 1054857590325 := rfl
  have hBridge37 : (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) = N3.frac (1993983060675310577401) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082P06LogY ^ 2) = (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogY) := pow_two q11EdgeS004G005082P06LogY
  have hBridge39 : (q11EdgeS004G005082P06LogY ^ 2) = N3.frac (1993983060675310577401) (1112724535866265533605625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1112724535866265533605625 - (1993983060675310577401 : Int) * 1) * (1112724535866265533605625 : Int) = (1110730552805590223028224 : Int) * 1 * 1112724535866265533605625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2)) = N3.frac (1110730552805590223028224) (1112724535866265533605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2002256992337592202965163501334028883689499056257773712413342789404849038323213216963422468535359314837458649393403281182010843956862633009254932403564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1112724535866265533605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1998668982549768404538655435945393894501215239774255649350031210663059880364170121593817142301561811273698273861686512597101817201950720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1110730552805590223028224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * 1112724535866265533605625 * (1998668982549768404538655435945393894501215239774255649350031210663059880364170121593817142301561811273698273861686512597101817201950720000000000000000000000 : Int) = (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * 2002256992337592202965163501334028883689499056257773712413342789404849038323213216963422468535359314837458649393403281182010843956862633009254932403564453125 * (1110730552805590223028224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))) = N3.frac (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851) (1998668982549768404538655435945393894501215239774255649350031210663059880364170121593817142301561811273698273861686512597101817201950720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1998668982549768404538655435945393894501215239774255649350031210663059880364170121593817142301561811273698273861686512597101817201950720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * (999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 : Int) = (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * 1 * 1998668982549768404538655435945393894501215239774255649350031210663059880364170121593817142301561811273698273861686512597101817201950720000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2)))) = N3.frac (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851) (999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G005082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G005082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1010203552875 : Int) * 549755813888 - (505101776437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G005082P06LogUp - q11EdgeS004G005082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1010203552874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (505101776437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1010203552874 : Int) = (1 : Int) * 1099511627776 * (505101776437 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082P06LogUp - q11EdgeS004G005082P06LogDown) / q11EdgeS004G005082P06LogDown) = N3.frac (1) (1010203552874) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1676800339095534497407905990881842788531651125733072258645796238007540323791783554824213212267365459060504122138788891985669133600152 : Int) * 999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 - (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * 19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375) * (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 : Int) = (-186247336758818423393317866110006529922890280227775747125587431531723470416647013150131376484931098278667729789052829091327009521956924961441509120850169077 : Int) * 19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 * 999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) = N3.frac (-186247336758818423393317866110006529922890280227775747125587431531723470416647013150131376484931098278667729789052829091327009521956924961441509120850169077) (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186247336758818423393317866110006529922890280227775747125587431531723470416647013150131376484931098278667729789052829091327009521956924961441509120850169077 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000) * (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 : Int) = (1337661610380866727833246879118132552975469923786696491364762398996450833766138660841946892413157906943577476308454591498979094854495300131884246874174354187 : Int) * 2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogK : Rat) * L2.lo)) = N3.frac (1337661610380866727833246879118132552975469923786696491364762398996450833766138660841946892413157906943577476308454591498979094854495300131884246874174354187) (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1676800339095534497407905990881842788531651125733072258645796238007540323791783554824213212267365459060504122138788891985669133600152 : Int) * 999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 + (2806658154720095855324251920025910768770605374850242052697358600565475146501118955833513558337225130697446799708118517433724741957630681851 : Int) * 19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375) * (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) = (-310412227931364018406703308902641277493636386856280607558206303651097397580448617770067886466679487685346788508770423370935151343725747088421074178791948221 : Int) * 19793602285013872536936320834526747458320502139091275035787606742166461485195212955537536661704302331444777889291903512477874755859375 * 999334491274884202269327717972696947250607619887127824675015605331529940182085060796908571150780905636849136930843256298550908600975360000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) = N3.frac (-310412227931364018406703308902641277493636386856280607558206303651097397580448617770067886466679487685346788508770423370935151343725747088421074178791948221) (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1010203552874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-310412227931364018406703308902641277493636386856280607558206303651097397580448617770067886466679487685346788508770423370935151343725747088421074178791948221 : Int) * 1010203552874 + (1 : Int) * 3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000) * (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) = (-310412227927736802428712249555336571359498539049529133221195314021757706889900818036011053279701814210683492758965543436450132285222067088421074178791948221 : Int) * 3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 * 1010203552874 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogUp - q11EdgeS004G005082P06LogDown) / q11EdgeS004G005082P06LogDown)) = N3.frac (-310412227927736802428712249555336571359498539049529133221195314021757706889900818036011053279701814210683492758965543436450132285222067088421074178791948221) (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-310412227927736802428712249555336571359498539049529133221195314021757706889900818036011053279701814210683492758965543436450132285222067088421074178791948221 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000) * (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Int) = (2229436017305071782952559885626236475546089335940491153069306631464785602105217029170335004664447506382647182164433020868061821844278066673549872477785833539 : Int) * 3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogUp - q11EdgeS004G005082P06LogDown) / q11EdgeS004G005082P06LogDown)) + ((q11EdgeS004G005082P06LogK : Rat) * L2.hi)) = N3.frac (2229436017305071782952559885626236475546089335940491153069306631464785602105217029170335004664447506382647182164433020868061821844278066673549872477785833539) (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (668979072611 : Int) * 2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 ≤ (1337661610380866727833246879118132552975469923786696491364762398996450833766138660841946892413157906943577476308454591498979094854495300131884246874174354187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565764882443365026863952980816490232891621209625200431459134603218052906340231540881652521008720426034184000246099391747009796653612846635284028181931098112 rfl
  have hInt115 : (1337661610380866727833246879118132552975469923786696491364762398996450833766138660841946892413157906943577476308454591498979094854495300131884246874174354187 : Int) * 1099511627776 < ((668979072611 : Int)+1) * 2198535880804745244992520979539933283951336763751681214285034331729365868400587133753198856531717992401068101247855163856811998922145792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632770998361380218128567998723443051059715554126480782825899728511312962060355592871546335522997566366884101001755772109802202268532945364715971818068901887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogK : Rat) * L2.lo))) = N3.frac (668979072611) 1099511627776 := root129_rdn_cert (668979072611 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((668979072613 : Int)-1) * 3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 < (2229436017305071782952559885626236475546089335940491153069306631464785602105217029170335004664447506382647182164433020868061821844278066673549872477785833539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266903781339984283392994496857685683875933266386656454030515244437400740639625864826661552520216896438899881725309936583898944445330052367524234778864779263 rfl
  have hInt119 : (2229436017305071782952559885626236475546089335940491153069306631464785602105217029170335004664447506382647182164433020868061821844278066673549872477785833539 : Int) * 1099511627776 ≤ (668979072613 : Int) * 3664226468007908741654201632566555473252227939586135357141723886215609780667645222921998094219529987335113502079758606428019998203576320000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2397322686667924458261207135708869789376294673199478903111208641778209040028019358095336541699313090896213620354448669844121053758246267632475765221135220736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogUp - q11EdgeS004G005082P06LogDown) / q11EdgeS004G005082P06LogDown)) + ((q11EdgeS004G005082P06LogK : Rat) * L2.hi))) = N3.frac (668979072613) 1099511627776 := root129_rup_cert (668979072613 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082P06LogPositive.lo = N3.frac (668979072611) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082P06LogPositive.hi = N3.frac (668979072613) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (668979072611 : Int) * 1099511627776 = (668979072611 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogK : Rat) * L2.lo))) = q11EdgeS004G005082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (668979072613 : Int) * 1099511627776 = (668979072613 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082P06LogY * q11EdgeS004G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P06LogY) * q11EdgeS004G005082P06LogP6) / ((1 : Rat) - (q11EdgeS004G005082P06LogY ^ 2))))) + ((q11EdgeS004G005082P06LogUp - q11EdgeS004G005082P06LogDown) / q11EdgeS004G005082P06LogDown)) + ((q11EdgeS004G005082P06LogK : Rat) * L2.hi))) = q11EdgeS004G005082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082P06LogValue : QI := ⟨((668979072611 : Rat) / 1099511627776), ((668979072613 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P06LogValue_exact : logI q11EdgeS004G005082P06LogArgument = q11EdgeS004G005082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P06LogArgument q11EdgeS004G005082P06LogK q11EdgeS004G005082P06LogPositive q11EdgeS004G005082P06LogValue q11EdgeS004G005082P06LogK_exact q11EdgeS004G005082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P06LogArgument = N3.frac (86079264528677696035056645798277557937681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (86079264528677696035056645798277557937681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86079264528677696035056645798277557937680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P06LogPositive.lo = N3.frac (668979072611) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082P06LogPositive.hi = N3.frac (668979072613) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082P06LogValue.lo = N3.frac (668979072611) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082P06LogValue.hi = N3.frac (668979072613) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (668979072611 : Int) * 1099511627776 = (668979072611 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082P06LogPositive.lo = q11EdgeS004G005082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (668979072613 : Int) * 1099511627776 = (668979072613 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082P06LogPositive.hi = q11EdgeS004G005082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P06AtanMagnitude : Rat := ((262375172679581983209 : Rat) / 131295595090000000000)
def q11EdgeS004G005082P06AtanReduced : Rat := ((131295595090000000000 : Rat) / 262375172679581983209)
def q11EdgeS004G005082P06AtanRatio : Rat := ((216017500418016791 : Rat) / 656045940449163966418)
def q11EdgeS004G005082P06AtanDown : Rat := ((181019147 : Rat) / 549755813888)
def q11EdgeS004G005082P06AtanUp : Rat := ((362038295 : Rat) / 1099511627776)
def q11EdgeS004G005082P06AtanIndex : Nat := 2
theorem q11EdgeS004G005082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P06AtanArgument = q11EdgeS004G005082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P06AtanArgument = N3.frac (262375172679581983209) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (262375172679581983209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262375172679581983209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P06AtanMagnitude = N3.frac (262375172679581983209) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (262375172679581983209 : Int) * 131295595090000000000 = (262375172679581983209 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P06AtanArgument = q11EdgeS004G005082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P06AtanMagnitude = q11EdgeS004G005082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P06AtanMagnitude = N3.frac (262375172679581983209) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (262375172679581983209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131079577589581983208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (262375172679581983209 : Int) = (131295595090000000000 : Int) * 1 * (262375172679581983209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P06AtanMagnitude) = N3.frac (131295595090000000000) (262375172679581983209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P06AtanReduced = N3.frac (131295595090000000000) (262375172679581983209) := rfl
  have hInt14 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 262375172679581983209 = (131295595090000000000 : Int) * 262375172679581983209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P06AtanMagnitude) = q11EdgeS004G005082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P06AtanIndex_exact : atIdx q11EdgeS004G005082P06AtanReduced = q11EdgeS004G005082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P06AtanReduced = N3.frac (131295595090000000000) (262375172679581983209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (262375172679581983209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262375172679581983208 rfl
  have hInt12 : (1 : Int) * 262375172679581983209 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787989588040418016791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (262375172679581983209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262375172679581983208 rfl
  have hInt24 : (3 : Int) * 262375172679581983209 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263239242681254050373 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (262375172679581983209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262375172679581983208 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (131295595090000000000 : Int) * 8 < (5 : Int) * 262375172679581983209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261511102677909916044 rfl
  have hBridge37 : q11EdgeS004G005082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G005082P06AtanIndex]
theorem q11EdgeS004G005082P06AtanRatio_exact : (q11EdgeS004G005082P06AtanReduced - (q11EdgeS004G005082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P06AtanReduced * ((q11EdgeS004G005082P06AtanIndex : Rat) / 4)) = q11EdgeS004G005082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P06AtanReduced = N3.frac (131295595090000000000) (262375172679581983209) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G005082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G005082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524750345359163966418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 2 - (1 : Int) * 262375172679581983209) * (524750345359163966418 : Int) = (216017500418016791 : Int) * 262375172679581983209 * 2 := rfl
  have hBridge16 : (q11EdgeS004G005082P06AtanReduced - ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (216017500418016791) (524750345359163966418) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (262375172679581983209 : Int) = (65647797545000000000 : Int) * 262375172679581983209 * 2 := rfl
  have hBridge22 : (q11EdgeS004G005082P06AtanReduced * ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (65647797545000000000) (262375172679581983209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 262375172679581983209 + (65647797545000000000 : Int) * 1) * (262375172679581983209 : Int) = (328022970224581983209 : Int) * 1 * 262375172679581983209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P06AtanReduced * ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (328022970224581983209) (262375172679581983209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524750345359163966418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (262375172679581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (656045940449163966418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328022970224581983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (216017500418016791 : Int) * 262375172679581983209 * (656045940449163966418 : Int) = (216017500418016791 : Int) * 524750345359163966418 * (328022970224581983209 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P06AtanReduced - ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P06AtanReduced * ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (216017500418016791) (656045940449163966418) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P06AtanRatio = N3.frac (216017500418016791) (656045940449163966418) := rfl
  have hInt35 : (656045940449163966418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (656045940449163966418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (216017500418016791 : Int) * 656045940449163966418 = (216017500418016791 : Int) * 656045940449163966418 := rfl
  have hBridge38 : ((q11EdgeS004G005082P06AtanReduced - ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P06AtanReduced * ((q11EdgeS004G005082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P06AtanDown_exact : rdn q11EdgeS004G005082P06AtanRatio = q11EdgeS004G005082P06AtanDown := by
  have hBridge1 : q11EdgeS004G005082P06AtanRatio = N3.frac (216017500418016791) (656045940449163966418) := rfl
  have hInt2 : 0 < (656045940449163966418 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (362038294 : Int) * 656045940449163966418 ≤ (216017500418016791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446875486181863975924 rfl
  have hInt4 : (216017500418016791 : Int) * 1099511627776 < ((362038294 : Int)+1) * 656045940449163966418 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209170454267299990493 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P06AtanRatio) = N3.frac (362038294) 1099511627776 := root129_rdn_cert (362038294 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (362038294 : Int) * 549755813888 = (181019147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P06AtanRatio) = q11EdgeS004G005082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P06AtanUp_exact : rup q11EdgeS004G005082P06AtanRatio = q11EdgeS004G005082P06AtanUp := by
  have hBridge1 : q11EdgeS004G005082P06AtanRatio = N3.frac (216017500418016791) (656045940449163966418) := rfl
  have hInt2 : 0 < (656045940449163966418 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((362038295 : Int)-1) * 656045940449163966418 < (216017500418016791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446875486181863975923 rfl
  have hInt4 : (216017500418016791 : Int) * 1099511627776 ≤ (362038295 : Int) * 656045940449163966418 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209170454267299990494 rfl
  have hBridge5 : (rup q11EdgeS004G005082P06AtanRatio) = N3.frac (362038295) 1099511627776 := root129_rup_cert (362038295 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P06AtanUp = N3.frac (362038295) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (362038295 : Int) * 1099511627776 = (362038295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P06AtanRatio) = q11EdgeS004G005082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P06AtanH0 : Rat := ((8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G005082P06AtanH1 : Rat := ((9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G005082P06AtanH2 : Rat := ((19131639391694761494286598737736497329207329536103743081202757664726026637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G005082P06AtanH3 : Rat := ((9043040618415557495966433685114242419996286319375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G005082P06AtanH4 : Rat := ((3324545709028846004973503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G005082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P06AtanP1 : Rat := ((32767931580607609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G005082P06AtanP2 : Rat := ((1073737340071381476679153628696881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G005082P06AtanP3 : Rat := ((35184151695002633015365303745111665024580863167529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G005082P06AtanP4 : Rat := ((1152911875463565513794588216669569895828608296124852903354179128161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G005082P06AtanP5 : Rat := ((37778537453660115170607154436373897766281944748874083932874219926397828650262777049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G005082P06AtanP6 : Rat := ((1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G005082P06AtanH6_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 6 0 = q11EdgeS004G005082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P06AtanH5_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 5 1 = q11EdgeS004G005082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-32767931580607609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH6)) = q11EdgeS004G005082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P06AtanDown ^ 2) 5 0 q11EdgeS004G005082P06AtanH6 q11EdgeS004G005082P06AtanH5 q11EdgeS004G005082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2469cac984cc638d : q11EdgeS004G005082P06AtanH4 = N3.frac (3324545709028846004973503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanH4_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 4 2 = q11EdgeS004G005082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH4 = N3.frac (3324545709028846004973503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2469cac984cc638d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-32767931580607609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-32767931580607609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH5) = N3.frac (-32767931580607609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-32767931580607609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324545709028846004973503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH5)) = N3.frac (3324545709028846004973503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324545709028846004973503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324545709028846004973503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH5)) = q11EdgeS004G005082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P06AtanDown ^ 2) 4 1 q11EdgeS004G005082P06AtanH5 q11EdgeS004G005082P06AtanH4 q11EdgeS004G005082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5c941b4a3507960 : q11EdgeS004G005082P06AtanH3 = N3.frac (9043040618415557495966433685114242419996286319375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanH3_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 3 3 = q11EdgeS004G005082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH3 = N3.frac (9043040618415557495966433685114242419996286319375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5c941b4a3507960
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P06AtanH4 = N3.frac (3324545709028846004973503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2469cac984cc638d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-32767931580607609 : Int) * (3324545709028846004973503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-108938486330059838031045394109160685184327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH4) = N3.frac (-108938486330059838031045394109160685184327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-108938486330059838031045394109160685184327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043040618415557495966433685114242419996286319375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH4)) = N3.frac (9043040618415557495966433685114242419996286319375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043040618415557495966433685114242419996286319375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043040618415557495966433685114242419996286319375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH4)) = q11EdgeS004G005082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P06AtanDown ^ 2) 3 2 q11EdgeS004G005082P06AtanH4 q11EdgeS004G005082P06AtanH3 q11EdgeS004G005082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b259ad420af55b24 : q11EdgeS004G005082P06AtanH2 = N3.frac (19131639391694761494286598737736497329207329536103743081202757664726026637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanH2_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 2 4 = q11EdgeS004G005082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH2 = N3.frac (19131639391694761494286598737736497329207329536103743081202757664726026637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b259ad420af55b24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P06AtanH3 = N3.frac (9043040618415557495966433685114242419996286319375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5c941b4a3507960
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-32767931580607609 : Int) * (9043040618415557495966433685114242419996286319375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-296321736264896508902499083444997428906950513689941551896729124375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH3) = N3.frac (-296321736264896508902499083444997428906950513689941551896729124375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-296321736264896508902499083444997428906950513689941551896729124375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131639391694761494286598737736497329207329536103743081202757664726026637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH3)) = N3.frac (19131639391694761494286598737736497329207329536103743081202757664726026637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131639391694761494286598737736497329207329536103743081202757664726026637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131639391694761494286598737736497329207329536103743081202757664726026637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH3)) = q11EdgeS004G005082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P06AtanDown ^ 2) 2 3 q11EdgeS004G005082P06AtanH3 q11EdgeS004G005082P06AtanH2 q11EdgeS004G005082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97ba10b66a495991 : q11EdgeS004G005082P06AtanH1 = N3.frac (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanH1_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 1 5 = q11EdgeS004G005082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH1 = N3.frac (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97ba10b66a495991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P06AtanH2 = N3.frac (19131639391694761494286598737736497329207329536103743081202757664726026637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b259ad420af55b24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-32767931580607609 : Int) * (19131639391694761494286598737736497329207329536103743081202757664726026637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-626904250611911321168350090685845894524755845279262929358852806494889546668380012778880933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH2) = N3.frac (-626904250611911321168350090685845894524755845279262929358852806494889546668380012778880933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-626904250611911321168350090685845894524755845279262929358852806494889546668380012778880933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH2)) = N3.frac (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH2)) = q11EdgeS004G005082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P06AtanDown ^ 2) 1 4 q11EdgeS004G005082P06AtanH2 q11EdgeS004G005082P06AtanH1 q11EdgeS004G005082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5dcb086d8033f0a4 : q11EdgeS004G005082P06AtanH0 = N3.frac (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanH0_exact : hsum (-q11EdgeS004G005082P06AtanDown ^ 2) 0 6 = q11EdgeS004G005082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge8 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (-32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P06AtanH0 = N3.frac (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5dcb086d8033f0a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P06AtanH1 = N3.frac (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97ba10b66a495991
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-32767931580607609 : Int) * (9636972132817042923894343170032068268709276269470459210146574770188848908534827688168898199289947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-315783643492371046188741814778595637394154634678007824874080480091120374863366588029473969795098803943798625406723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH1) = N3.frac (-315783643492371046188741814778595637394154634678007824874080480091120374863366588029473969795098803943798625406723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-315783643492371046188741814778595637394154634678007824874080480091120374863366588029473969795098803943798625406723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH1)) = N3.frac (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P06AtanDown ^ 2)) * q11EdgeS004G005082P06AtanH1)) = q11EdgeS004G005082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P06AtanDown ^ 2) 0 5 q11EdgeS004G005082P06AtanH1 q11EdgeS004G005082P06AtanH0 q11EdgeS004G005082P06AtanH1_exact hBridge33
theorem q11EdgeS004G005082P06AtanP0_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_21b4429bfc386351 : q11EdgeS004G005082P06AtanP1 = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanP1_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP1 = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21b4429bfc386351
  have hBridge2 : q11EdgeS004G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge10 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (32767931580607609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06AtanP0 * (q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32767931580607609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (32767931580607609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P06AtanP0 * (q11EdgeS004G005082P06AtanDown ^ 2)) = q11EdgeS004G005082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06AtanDown ^ 2) 0 q11EdgeS004G005082P06AtanP0 q11EdgeS004G005082P06AtanP1 q11EdgeS004G005082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a0ce4223a9464341 : q11EdgeS004G005082P06AtanP2 = N3.frac (1073737340071381476679153628696881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanP2_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP2 = N3.frac (1073737340071381476679153628696881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0ce4223a9464341
  have hBridge2 : q11EdgeS004G005082P06AtanP1 = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_21b4429bfc386351
  have hBridge3 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge10 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32767931580607609 : Int) * (32767931580607609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1073737340071381476679153628696881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06AtanP1 * (q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (1073737340071381476679153628696881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1073737340071381476679153628696881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1073737340071381476679153628696881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P06AtanP1 * (q11EdgeS004G005082P06AtanDown ^ 2)) = q11EdgeS004G005082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06AtanDown ^ 2) 1 q11EdgeS004G005082P06AtanP1 q11EdgeS004G005082P06AtanP2 q11EdgeS004G005082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68ef76acac576669 : q11EdgeS004G005082P06AtanP3 = N3.frac (35184151695002633015365303745111665024580863167529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanP3_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP3 = N3.frac (35184151695002633015365303745111665024580863167529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68ef76acac576669
  have hBridge2 : q11EdgeS004G005082P06AtanP2 = N3.frac (1073737340071381476679153628696881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0ce4223a9464341
  have hBridge3 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge10 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1073737340071381476679153628696881 : Int) * (32767931580607609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (35184151695002633015365303745111665024580863167529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06AtanP2 * (q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (35184151695002633015365303745111665024580863167529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35184151695002633015365303745111665024580863167529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (35184151695002633015365303745111665024580863167529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P06AtanP2 * (q11EdgeS004G005082P06AtanDown ^ 2)) = q11EdgeS004G005082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06AtanDown ^ 2) 2 q11EdgeS004G005082P06AtanP2 q11EdgeS004G005082P06AtanP3 q11EdgeS004G005082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0be7aed89880322 : q11EdgeS004G005082P06AtanP4 = N3.frac (1152911875463565513794588216669569895828608296124852903354179128161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanP4_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP4 = N3.frac (1152911875463565513794588216669569895828608296124852903354179128161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d0be7aed89880322
  have hBridge2 : q11EdgeS004G005082P06AtanP3 = N3.frac (35184151695002633015365303745111665024580863167529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68ef76acac576669
  have hBridge3 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge10 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35184151695002633015365303745111665024580863167529 : Int) * (32767931580607609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1152911875463565513794588216669569895828608296124852903354179128161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06AtanP3 * (q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (1152911875463565513794588216669569895828608296124852903354179128161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1152911875463565513794588216669569895828608296124852903354179128161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1152911875463565513794588216669569895828608296124852903354179128161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P06AtanP3 * (q11EdgeS004G005082P06AtanDown ^ 2)) = q11EdgeS004G005082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06AtanDown ^ 2) 3 q11EdgeS004G005082P06AtanP3 q11EdgeS004G005082P06AtanP4 q11EdgeS004G005082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_841f4bdd8149c4fd : q11EdgeS004G005082P06AtanP5 = N3.frac (37778537453660115170607154436373897766281944748874083932874219926397828650262777049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanP5_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP5 = N3.frac (37778537453660115170607154436373897766281944748874083932874219926397828650262777049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_841f4bdd8149c4fd
  have hBridge2 : q11EdgeS004G005082P06AtanP4 = N3.frac (1152911875463565513794588216669569895828608296124852903354179128161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d0be7aed89880322
  have hBridge3 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge10 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1152911875463565513794588216669569895828608296124852903354179128161 : Int) * (32767931580607609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (37778537453660115170607154436373897766281944748874083932874219926397828650262777049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06AtanP4 * (q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (37778537453660115170607154436373897766281944748874083932874219926397828650262777049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37778537453660115170607154436373897766281944748874083932874219926397828650262777049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (37778537453660115170607154436373897766281944748874083932874219926397828650262777049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P06AtanP4 * (q11EdgeS004G005082P06AtanDown ^ 2)) = q11EdgeS004G005082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06AtanDown ^ 2) 4 q11EdgeS004G005082P06AtanP4 q11EdgeS004G005082P06AtanP5 q11EdgeS004G005082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f859976abb0ca7b : q11EdgeS004G005082P06AtanP6 = N3.frac (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanP6_exact : (q11EdgeS004G005082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P06AtanP6 = N3.frac (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f859976abb0ca7b
  have hBridge2 : q11EdgeS004G005082P06AtanP5 = N3.frac (37778537453660115170607154436373897766281944748874083932874219926397828650262777049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_841f4bdd8149c4fd
  have hBridge3 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (181019147 : Int) * (181019147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (32767931580607609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P06AtanDown ^ 2) = (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanDown) := pow_two q11EdgeS004G005082P06AtanDown
  have hBridge10 : (q11EdgeS004G005082P06AtanDown ^ 2) = N3.frac (32767931580607609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37778537453660115170607154436373897766281944748874083932874219926397828650262777049 : Int) * (32767931580607609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P06AtanP5 * (q11EdgeS004G005082P06AtanDown ^ 2)) = N3.frac (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P06AtanP5 * (q11EdgeS004G005082P06AtanDown ^ 2)) = q11EdgeS004G005082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P06AtanDown ^ 2) 5 q11EdgeS004G005082P06AtanP5 q11EdgeS004G005082P06AtanP6 q11EdgeS004G005082P06AtanP5_exact hBridge19
def q11EdgeS004G005082P06AtanSeries : QI := ⟨((6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653 : Rat) / (45045 * 2 ^ 507)), ((6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G005082P06AtanShifted : QI := ⟨((835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G005082P06AtanPositive : QI := ⟨((398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G005082P06AtanValue : QI := ⟨((1216960850609 : Rat) / 1099511627776), ((1216960850611 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_639b7c4a91fcced8 : q11EdgeS004G005082P06AtanSeries.lo = N3.frac (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca45ce5fbc40fe1e : q11EdgeS004G005082P06AtanSeries.hi = N3.frac (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanSeries_exact : atser q11EdgeS004G005082P06AtanRatio = q11EdgeS004G005082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P06AtanRatio q11EdgeS004G005082P06AtanDown q11EdgeS004G005082P06AtanUp q11EdgeS004G005082P06AtanH0 q11EdgeS004G005082P06AtanP6 q11EdgeS004G005082P06AtanSeries
    q11EdgeS004G005082P06AtanDown_exact q11EdgeS004G005082P06AtanUp_exact q11EdgeS004G005082P06AtanH0_exact q11EdgeS004G005082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P06AtanDown = N3.frac (181019147) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G005082P06AtanUp = N3.frac (362038295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P06AtanH0 = N3.frac (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5dcb086d8033f0a4
  have hBridge7 : q11EdgeS004G005082P06AtanP6 = N3.frac (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f859976abb0ca7b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (181019147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181019147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (181019147 : Int) * (8737788578328796217743953743866033018818845586463782775076388671245051168926846561820639655209309097406473879331814109437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (1581707035115421376872836771122085779340422375586388704337620737109242590570490670020654957380363239271859813914425920052850390239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanH0) = N3.frac (1581707035115421376872836771122085779340422375586388704337620737109242590570490670020654957380363239271859813914425920052850390239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (181019147 : Int) * (1237924530496956653849056232548290787803372304168319070514518384558446456967633085630783823119965841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) = N3.frac (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) / (13 : Rat)) = N3.frac (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1581707035115421376872836771122085779340422375586388704337620737109242590570490670020654957380363239271859813914425920052850390239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanH0) - ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) / (13 : Rat))) = N3.frac (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1581707035115421376872836771122085779340422375586388704337620737109242590570490670020654957380363239271859813914425920052850390239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (224088042560934579575730425970925234716124458223973662568370969088587949285453147769862444602575095206957627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (6214541039905691470854648964208397139471442127193539704675532377898925022359460544737286066204682152011805346282874952477701340912464868537556598839279763 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanH0) + ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) / (13 : Rat))) = N3.frac (6214541039905691470854648964208397139471442127193539704675532377898925022359460544737286066204682152011805346282874952477701340912464868537556598839279763) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((362038295 : Int) * 549755813888 - (181019147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G005082P06AtanUp - q11EdgeS004G005082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6214541039905691470854648964208397139471442127193539704675532377898925022359460544737286066204682152011805346282874952477701340912464868537556598839279763 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanH0) + ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P06AtanUp - q11EdgeS004G005082P06AtanDown)) = N3.frac (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082P06AtanSeries.lo = N3.frac (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_639b7c4a91fcced8
  have hBridge52 : q11EdgeS004G005082P06AtanSeries.hi = N3.frac (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca45ce5fbc40fe1e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanH0) - ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) / (13 : Rat))) = q11EdgeS004G005082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanH0) + ((q11EdgeS004G005082P06AtanDown * q11EdgeS004G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P06AtanUp - q11EdgeS004G005082P06AtanDown)) = q11EdgeS004G005082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bcd60984519899da : q11EdgeS004G005082P06AtanShifted.lo = N3.frac (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0985b7366cd6a63 : q11EdgeS004G005082P06AtanShifted.hi = N3.frac (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanShifted_exact : atanS q11EdgeS004G005082P06AtanReduced = q11EdgeS004G005082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P06AtanReduced q11EdgeS004G005082P06AtanRatio q11EdgeS004G005082P06AtanIndex q11EdgeS004G005082P06AtanSeries q11EdgeS004G005082P06AtanShifted
    q11EdgeS004G005082P06AtanIndex_exact q11EdgeS004G005082P06AtanRatio_exact q11EdgeS004G005082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P06AtanSeries.lo = N3.frac (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_639b7c4a91fcced8
  have hBridge9 : q11EdgeS004G005082P06AtanSeries.hi = N3.frac (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca45ce5fbc40fe1e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (6214541039905691470854648964208397139471440574263404757398895918087073043847583961994790574067200553200989562368386404287387295765723772692146814622924653 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G005082P06AtanSeries.lo) = N3.frac (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (6214541057071116696560687790207426340647366961476450268194041348901210819029976899124046607991692456271448393267055141975230799936568147892236873695461523 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G005082P06AtanSeries.hi) = N3.frac (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P06AtanShifted.lo = N3.frac (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcd60984519899da
  have hBridge21 : q11EdgeS004G005082P06AtanShifted.hi = N3.frac (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0985b7366cd6a63
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G005082P06AtanSeries.lo) = q11EdgeS004G005082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G005082P06AtanSeries.hi) = q11EdgeS004G005082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2a1744ae3f05ef65 : q11EdgeS004G005082P06AtanPositive.lo = N3.frac (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab1a2dc276408f35 : q11EdgeS004G005082P06AtanPositive.hi = N3.frac (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P06AtanPositive_exact : atanP q11EdgeS004G005082P06AtanMagnitude = q11EdgeS004G005082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P06AtanMagnitude q11EdgeS004G005082P06AtanReduced q11EdgeS004G005082P06AtanShifted q11EdgeS004G005082P06AtanPositive
    q11EdgeS004G005082P06AtanReduced_exact q11EdgeS004G005082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P06AtanMagnitude = N3.frac (262375172679581983209) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (262375172679581983209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131079577589581983208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P06AtanShifted.lo = N3.frac (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcd60984519899da
  have hBridge24 : q11EdgeS004G005082P06AtanShifted.hi = N3.frac (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0985b7366cd6a63
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (167024744580693813197679798487816612143117676874762641206602723954724014423275839539489159853098640866520976435445945887051644689163145388367004074236762972339361578804743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P06AtanShifted.hi) = N3.frac (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (835123722901832043469804286527696352632471550208851034135251342983553601110386921031220058791566401862909388269451211341117012898173384838809374681393609761270023427162589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P06AtanShifted.lo) = N3.frac (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P06AtanPositive.lo = N3.frac (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a1744ae3f05ef65
  have hBridge46 : q11EdgeS004G005082P06AtanPositive.hi = N3.frac (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab1a2dc276408f35
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P06AtanShifted.hi) = q11EdgeS004G005082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P06AtanShifted.lo) = q11EdgeS004G005082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P06AtanValue_exact : atanI q11EdgeS004G005082P06AtanArgument = q11EdgeS004G005082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P06AtanArgument q11EdgeS004G005082P06AtanMagnitude q11EdgeS004G005082P06AtanPositive q11EdgeS004G005082P06AtanValue
    q11EdgeS004G005082P06AtanMagnitude_exact q11EdgeS004G005082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P06AtanArgument = N3.frac (262375172679581983209) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (262375172679581983209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262375172679581983209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P06AtanPositive.lo = N3.frac (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a1744ae3f05ef65
  have hBridge10 : q11EdgeS004G005082P06AtanPositive.hi = N3.frac (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab1a2dc276408f35
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1216960850609 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 351261524463492086384813109609134619509217915825856363921035697127234874427123437055082531477748813368724959821179940132823955705985239797402973282758073553964986875772928 rfl
  have hInt13 : (398438462901251912631738380903428467371761053934122284523079461755056677817561603151150633791918140175634219511767264425698092016396720222157990358834890937413688219343353 : Int) * 1099511627776 < ((1216960850609 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8723533965906620975402051263910311671442828715183317334518159503356792709225599382214590858238375983964714706471288867689206699067024680348939620717126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P06AtanPositive.lo) = N3.frac (1216960850609) 1099511627776 := root129_rdn_cert (1216960850609 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1216960850611 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1756307634191693158986464829121886565776076624297862237699825114839247812428287920123828655610059906109073137968389168795062099272480782035233614864762416577758799956279295 rfl
  have hInt17 : (1992192314507896585686286236889264012625927482857399717792676104178875852125189138837743701111926229258799019525014519956448912492817223938828426544090966399439023386164771 : Int) * 1099511627776 ≤ (1216960850611 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43617657955300377814610975243338090127227098407336168577944168313710523253457262062656956069876040654375234669866976207503712752780540353525949652613583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G005082P06AtanPositive.hi) = N3.frac (1216960850611) 1099511627776 := root129_rup_cert (1216960850611 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P06AtanValue.lo = N3.frac (1216960850609) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P06AtanValue.hi = N3.frac (1216960850611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1216960850609 : Int) * 1099511627776 = (1216960850609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P06AtanPositive.lo) = q11EdgeS004G005082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1216960850611 : Int) * 1099511627776 = (1216960850611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P06AtanPositive.hi) = q11EdgeS004G005082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P06 : EV := ⟨⟨((-1477817823 : Rat) / 8589934592), ((-189160681341 : Rat) / 1099511627776)⟩, ⟨((668979072611 : Rat) / 2199023255552), ((668979072613 : Rat) / 2199023255552)⟩, ⟨((1216960850609 : Rat) / 1099511627776), ((1216960850611 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P06AtU_exact : edge q11EdgeS004G005082P06U q11EdgeS004G005082Y = q11EdgeS004G005082P06 := by
  refine q11Edge082_exact q11EdgeS004G005082P06U q11EdgeS004G005082Y q11EdgeS004G005082P06LogArgument q11EdgeS004G005082P06AtanArgument q11EdgeS004G005082P06LogValue q11EdgeS004G005082P06AtanValue q11EdgeS004G005082P06
    q11EdgeS004G005082P06LogArgument_exact q11EdgeS004G005082P06AtanArgument_exact q11EdgeS004G005082P06LogValue_exact q11EdgeS004G005082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P06U = N3.frac (262375172679581983209) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (262375172679581983209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262375172679581983209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P06LogValue.lo = N3.frac (668979072611) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082P06LogValue.hi = N3.frac (668979072613) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (668979072611 : Int) * (2199023255552 : Int) = (668979072611 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) = N3.frac (668979072611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (668979072613 : Int) * (2199023255552 : Int) = (668979072613 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) = N3.frac (668979072613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P06AtanValue.lo = N3.frac (1216960850609) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P06AtanValue.hi = N3.frac (1216960850611) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((668979072611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1530044182941 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1530044182941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (262375172679581983209 : Int) * (-1530044182941 : Int) * (475948065229504520887897948160000 : Int) = (-401445606706534801092438786237669 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) - (1 : Rat))) = N3.frac (-401445606706534801092438786237669) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1216960850609 : Int) * (371834425960550406943670272 : Int) = (249658748565533193609078125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.lo) = N3.frac (249658748565533193609078125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-401445606706534801092438786237669 : Int) * 371834425960550406943670272 + (249658748565533193609078125 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (-81882408542652313272818786237669 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.lo)) = N3.frac (-81882408542652313272818786237669) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((668979072613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1530044182939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1530044182939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (262375172679581983209 : Int) * (-1530044182939 : Int) * (475948065229504520887897948160000 : Int) = (-401445606706010050747079622271251 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) - (1 : Rat))) = N3.frac (-401445606706010050747079622271251) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1216960850611 : Int) * (371834425960550406943670272 : Int) = (249658748565943492343734375 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.hi) = N3.frac (249658748565943492343734375) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-401445606706010050747079622271251 : Int) * 371834425960550406943670272 + (249658748565943492343734375 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (-81882408541602380547099622271251 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.hi)) = N3.frac (-81882408541602380547099622271251) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-189160681344 : Int) * 475948065229504520887897948160000 ≤ (-81882408542652313272818786237669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220538011674182085833162129145856 rfl
  have hInt80 : (-81882408542652313272818786237669 : Int) * 1099511627776 < ((-189160681344 : Int)+1) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255410053555322435054735819014143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.lo))) = N3.frac (-189160681344) 1099511627776 := root129_rdn_cert (-189160681344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-189160681341 : Int)-1) * 475948065229504520887897948160000 < (-81882408541602380547099622271251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423055121525943557011466012852223 rfl
  have hInt84 : (-81882408541602380547099622271251 : Int) * 1099511627776 ≤ (-189160681341 : Int) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52892943703560963876431935307776 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.hi))) = N3.frac (-189160681341) 1099511627776 := root129_rup_cert (-189160681341 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P06.g.lo = N3.frac (-1477817823) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-189160681344 : Int) * 8589934592 = (-1477817823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.lo))) = q11EdgeS004G005082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P06.g.hi = N3.frac (-189160681341) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-189160681341 : Int) * 1099511627776 = (-189160681341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P06AtanValue.hi))) = q11EdgeS004G005082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P06.l.lo = N3.frac (668979072611) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (668979072611 : Int) * 2199023255552 = (668979072611 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.lo) = q11EdgeS004G005082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P06.l.hi = N3.frac (668979072613) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (668979072613 : Int) * 2199023255552 = (668979072613 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P06LogValue.hi) = q11EdgeS004G005082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P06.a.lo = N3.frac (1216960850609) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1216960850609 : Int) * 1099511627776 = (1216960850609 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P06AtanValue.lo = q11EdgeS004G005082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P06.a.hi = N3.frac (1216960850611) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1216960850611 : Int) * 1099511627776 = (1216960850611 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P06AtanValue.hi = q11EdgeS004G005082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P06_exact : edge (q11EdgeS004G005082X - pinnedEdge 6) q11EdgeS004G005082Y = q11EdgeS004G005082P06 := by
  rw [q11EdgeS004G005082P06U_exact]
  exact q11EdgeS004G005082P06AtU_exact

end Li2Lean.P0.Q11Data
end
