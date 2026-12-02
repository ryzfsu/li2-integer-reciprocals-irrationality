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
def q11EdgeS004G005082P04U : Rat := ((316484203135245784459 : Rat) / 216436121822655205000)
def q11EdgeS004G005082P04LogArgument : Rat := ((117400784124188749733624224567930285922681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082P04AtanArgument : Rat := ((316484203135245784459 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082P04U_exact : q11EdgeS004G005082X - pinnedEdge 4 = q11EdgeS004G005082P04U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (24 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (316484203135245784459 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 4) = N3.frac (316484203135245784459) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P04U = N3.frac (316484203135245784459) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316484203135245784459 : Int) * 216436121822655205000 = (316484203135245784459 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 4) = q11EdgeS004G005082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P04LogArgument_exact : q11EdgeS004G005082P04U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P04LogArgument := by
  have hBridge1 : q11EdgeS004G005082P04U = N3.frac (316484203135245784459) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316484203135245784459 : Int) * (316484203135245784459 : Int) * (46844594829631244658081196313592025000000 : Int) = (100162250834151517625524224567930285922681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082P04U * q11EdgeS004G005082P04U) = N3.frac (100162250834151517625524224567930285922681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04U ^ 2) = (q11EdgeS004G005082P04U * q11EdgeS004G005082P04U) := pow_two q11EdgeS004G005082P04U
  have hBridge8 : (q11EdgeS004G005082P04U ^ 2) = N3.frac (100162250834151517625524224567930285922681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((100162250834151517625524224567930285922681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (117400784124188749733624224567930285922681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P04U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (117400784124188749733624224567930285922681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P04LogArgument = N3.frac (117400784124188749733624224567930285922681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117400784124188749733624224567930285922681 : Int) * 46844594829631244658081196313592025000000 = (117400784124188749733624224567930285922681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P04U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P04AtanArgument_exact : q11EdgeS004G005082P04U / q11EdgeS004G005082Y = q11EdgeS004G005082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P04U = N3.frac (316484203135245784459) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (316484203135245784459 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (316484203135245784459 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P04U / q11EdgeS004G005082Y) = N3.frac (316484203135245784459) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P04AtanArgument = N3.frac (316484203135245784459) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316484203135245784459 : Int) * 131295595090000000000 = (316484203135245784459 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P04U / q11EdgeS004G005082Y) = q11EdgeS004G005082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P04LogK : Int := 1
def q11EdgeS004G005082P04LogDown : Rat := ((86111540539 : Rat) / 68719476736)
def q11EdgeS004G005082P04LogUp : Rat := ((1377784648625 : Rat) / 1099511627776)
def q11EdgeS004G005082P04LogY : Rat := ((17392063803 : Rat) / 154831017275)
theorem q11EdgeS004G005082P04LogK_exact : logRed q11EdgeS004G005082P04LogArgument = q11EdgeS004G005082P04LogK := by
  have hBridge1 : q11EdgeS004G005082P04LogArgument = N3.frac (117400784124188749733624224567930285922681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10324099430622261091218845924339618412279 : Int) * 117400784124188749733624224567930285922681 + (25874006871855043401327007388336033305351 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P04LogArgument.num = (117400784124188749733624224567930285922681 : Int) ∧ q11EdgeS004G005082P04LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-10324099430622261091218845924339618412279) (25874006871855043401327007388336033305351) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 117400784124188749733624224567930285922681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117400784124188749733624224567930285922681 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117400784124188749733624224567930285922681 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (117400784124188749733624224567930285922681 : Int) * 1 * (93689189659262489316162392627184050000000 : Int) = (117400784124188749733624224567930285922681 : Int) * 46844594829631244658081196313592025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P04LogArgument / pow2z (1 : Int)) = N3.frac (117400784124188749733624224567930285922681) (93689189659262489316162392627184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (93689189659262489316162392627184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93689189659262489316162392627184049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117400784124188749733624224567930285922681 : Int) * 3 ≤ (4 : Int) * 93689189659262489316162392627184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22554406264483708063776896804945342231957 rfl
  have hBridge42 : (q11EdgeS004G005082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (93689189659262489316162392627184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93689189659262489316162392627184049999999 rfl
  have hInt45 : (2 : Int) * 93689189659262489316162392627184050000000 ≤ (117400784124188749733624224567930285922681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164823973054041270568547888449422757768043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117400784124188749733624224567930285922681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G005082P04LogDown_exact : rdn (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK) = q11EdgeS004G005082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogArgument = N3.frac (117400784124188749733624224567930285922681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93689189659262489316162392627184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117400784124188749733624224567930285922681 : Int) * 1 * (93689189659262489316162392627184050000000 : Int) = (117400784124188749733624224567930285922681 : Int) * 46844594829631244658081196313592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK) = N3.frac (117400784124188749733624224567930285922681) (93689189659262489316162392627184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (93689189659262489316162392627184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1377784648624 : Int) * 93689189659262489316162392627184050000000 ≤ (117400784124188749733624224567930285922681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11287625631101384622894402308837187987456 rfl
  have hInt18 : (117400784124188749733624224567930285922681 : Int) * 1099511627776 < ((1377784648624 : Int)+1) * 93689189659262489316162392627184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82401564028161104693267990318346862012543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK)) = N3.frac (1377784648624) 1099511627776 := root129_rdn_cert (1377784648624 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P04LogDown = N3.frac (86111540539) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377784648624 : Int) * 68719476736 = (86111540539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK)) = q11EdgeS004G005082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P04LogUp_exact : rup (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK) = q11EdgeS004G005082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogArgument = N3.frac (117400784124188749733624224567930285922681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93689189659262489316162392627184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117400784124188749733624224567930285922681 : Int) * 1 * (93689189659262489316162392627184050000000 : Int) = (117400784124188749733624224567930285922681 : Int) * 46844594829631244658081196313592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK) = N3.frac (117400784124188749733624224567930285922681) (93689189659262489316162392627184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (93689189659262489316162392627184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1377784648625 : Int)-1) * 93689189659262489316162392627184050000000 < (117400784124188749733624224567930285922681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11287625631101384622894402308837187987455 rfl
  have hInt18 : (117400784124188749733624224567930285922681 : Int) * 1099511627776 ≤ (1377784648625 : Int) * 93689189659262489316162392627184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82401564028161104693267990318346862012544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK)) = N3.frac (1377784648625) 1099511627776 := root129_rup_cert (1377784648625 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P04LogUp = N3.frac (1377784648625) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377784648625 : Int) * 1099511627776 = (1377784648625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P04LogArgument / pow2z q11EdgeS004G005082P04LogK)) = q11EdgeS004G005082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P04LogY_exact : logCoordinate q11EdgeS004G005082P04LogDown = q11EdgeS004G005082P04LogY := by
  have hBridge1 : q11EdgeS004G005082P04LogDown = N3.frac (86111540539) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((86111540539 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (17392063803 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P04LogDown - (1 : Rat)) = N3.frac (17392063803) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((86111540539 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (154831017275 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P04LogDown + (1 : Rat)) = N3.frac (154831017275) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17392063803 : Int) * 68719476736 * (154831017275 : Int) = (17392063803 : Int) * 68719476736 * (154831017275 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P04LogDown - (1 : Rat)) / (q11EdgeS004G005082P04LogDown + (1 : Rat))) = N3.frac (17392063803) (154831017275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P04LogDown = ((q11EdgeS004G005082P04LogDown - (1 : Rat)) / (q11EdgeS004G005082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P04LogDown = N3.frac (17392063803) (154831017275) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt23 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17392063803 : Int) * 154831017275 = (17392063803 : Int) * 154831017275 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P04LogDown = q11EdgeS004G005082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P04LogH0 : Rat := ((612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468 : Rat) / 609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125)
def q11EdgeS004G005082P04LogH1 : Rat := ((25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581 : Rat) / 76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375)
def q11EdgeS004G005082P04LogH2 : Rat := ((214093581983486573654855134169176932793444091692014074085426151618528 : Rat) / 1060812255450996674891023870240884170667489774605803870923915283203125)
def q11EdgeS004G005082P04LogH3 : Rat := ((6384243920842601262833924759845866204901623367 : Rat) / 44250949516264437620601904585436840794061328125)
def q11EdgeS004G005082P04LogH4 : Rat := ((266421437964473438087156 : Rat) / 2373291747130723494136875)
def q11EdgeS004G005082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P04LogP1 : Rat := ((302483883327622822809 : Rat) / 23972643910411348425625)
def q11EdgeS004G005082P04LogP2 : Rat := ((91496499672958936312711288719337410650481 : Rat) / 574687656055382306761063695914764166156640625)
def q11EdgeS004G005082P04LogP3 : Rat := ((27676216531961190655416164910071803519192569719150406093621129 : Rat) / 13776782538324632141441868444686807411266100968906543778232666015625)
def q11EdgeS004G005082P04LogP4 : Rat := ((8371609452403774739627834194330941709785211417232324196071973020394736011545531361 : Rat) / 330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625)
def q11EdgeS004G005082P04LogP5 : Rat := ((2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049 : Rat) / 7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625)
def q11EdgeS004G005082P04LogP6 : Rat := ((765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641 : Rat) / 189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625)
theorem q11EdgeS004G005082P04LogH6_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 6 0 = q11EdgeS004G005082P04LogH6 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P04LogH5_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 5 1 = q11EdgeS004G005082P04LogH5 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302483883327622822809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23972643910411348425625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH6)) = q11EdgeS004G005082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 5 0 q11EdgeS004G005082P04LogH6 q11EdgeS004G005082P04LogH5 q11EdgeS004G005082P04LogH6_exact hBridge32
theorem q11EdgeS004G005082P04LogH4_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 4 2 = q11EdgeS004G005082P04LogH4 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH4 = N3.frac (266421437964473438087156) (2373291747130723494136875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263699083014524832681875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302483883327622822809 : Int) * (1 : Int) * (263699083014524832681875 : Int) = (302483883327622822809 : Int) * 23972643910411348425625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH5) = N3.frac (302483883327622822809) (263699083014524832681875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263699083014524832681875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2373291747130723494136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 263699083014524832681875 + (302483883327622822809 : Int) * 9) * (2373291747130723494136875 : Int) = (266421437964473438087156 : Int) * 9 * 263699083014524832681875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH5)) = N3.frac (266421437964473438087156) (2373291747130723494136875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2373291747130723494136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2373291747130723494136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (266421437964473438087156 : Int) * 2373291747130723494136875 = (266421437964473438087156 : Int) * 2373291747130723494136875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH5)) = q11EdgeS004G005082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 4 1 q11EdgeS004G005082P04LogH5 q11EdgeS004G005082P04LogH4 q11EdgeS004G005082P04LogH5_exact hBridge32
theorem q11EdgeS004G005082P04LogH3_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 3 3 = q11EdgeS004G005082P04LogH3 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH3 = N3.frac (6384243920842601262833924759845866204901623367) (44250949516264437620601904585436840794061328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P04LogH4 = N3.frac (266421437964473438087156) (2373291747130723494136875) := rfl
  have hInt19 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2373291747130723494136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6321564216609205374371700655062405827723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302483883327622822809 : Int) * (266421437964473438087156 : Int) * (6321564216609205374371700655062405827723046875 : Int) = (8954243461913698351746300683351482454082356 : Int) * 23972643910411348425625 * 2373291747130723494136875 := rfl
  have hBridge23 : ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH4) = N3.frac (8954243461913698351746300683351482454082356) (6321564216609205374371700655062405827723046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6321564216609205374371700655062405827723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44250949516264437620601904585436840794061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6321564216609205374371700655062405827723046875 + (8954243461913698351746300683351482454082356 : Int) * 7) * (44250949516264437620601904585436840794061328125 : Int) = (6384243920842601262833924759845866204901623367 : Int) * 7 * 6321564216609205374371700655062405827723046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH4)) = N3.frac (6384243920842601262833924759845866204901623367) (44250949516264437620601904585436840794061328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44250949516264437620601904585436840794061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44250949516264437620601904585436840794061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6384243920842601262833924759845866204901623367 : Int) * 44250949516264437620601904585436840794061328125 = (6384243920842601262833924759845866204901623367 : Int) * 44250949516264437620601904585436840794061328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH4)) = q11EdgeS004G005082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 3 2 q11EdgeS004G005082P04LogH4 q11EdgeS004G005082P04LogH3 q11EdgeS004G005082P04LogH4_exact hBridge32
theorem q11EdgeS004G005082P04LogH2_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 2 4 = q11EdgeS004G005082P04LogH2 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH2 = N3.frac (214093581983486573654855134169176932793444091692014074085426151618528) (1060812255450996674891023870240884170667489774605803870923915283203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P04LogH3 = N3.frac (6384243920842601262833924759845866204901623367) (44250949516264437620601904585436840794061328125) := rfl
  have hInt19 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44250949516264437620601904585436840794061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302483883327622822809 : Int) * (6384243920842601262833924759845866204901623367 : Int) * (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) = (1931130893287238676650360121000098659946136770853299900643094977903 : Int) * 23972643910411348425625 * 44250949516264437620601904585436840794061328125 := rfl
  have hBridge23 : ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH3) = N3.frac (1931130893287238676650360121000098659946136770853299900643094977903) (1060812255450996674891023870240884170667489774605803870923915283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1060812255450996674891023870240884170667489774605803870923915283203125 + (1931130893287238676650360121000098659946136770853299900643094977903 : Int) * 5) * (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) = (214093581983486573654855134169176932793444091692014074085426151618528 : Int) * 5 * 1060812255450996674891023870240884170667489774605803870923915283203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH3)) = N3.frac (214093581983486573654855134169176932793444091692014074085426151618528) (1060812255450996674891023870240884170667489774605803870923915283203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214093581983486573654855134169176932793444091692014074085426151618528 : Int) * 1060812255450996674891023870240884170667489774605803870923915283203125 = (214093581983486573654855134169176932793444091692014074085426151618528 : Int) * 1060812255450996674891023870240884170667489774605803870923915283203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH3)) = q11EdgeS004G005082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 2 3 q11EdgeS004G005082P04LogH3 q11EdgeS004G005082P04LogH2 q11EdgeS004G005082P04LogH3_exact hBridge32
theorem q11EdgeS004G005082P04LogH1_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 1 5 = q11EdgeS004G005082P04LogH1 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH1 = N3.frac (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581) (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P04LogH2 = N3.frac (214093581983486573654855134169176932793444091692014074085426151618528) (1060812255450996674891023870240884170667489774605803870923915283203125) := rfl
  have hInt19 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060812255450996674891023870240884170667489774605803870923915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25430474455727063192920026103148294784435281373303152541113507314527403090125231475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302483883327622822809 : Int) * (214093581983486573654855134169176932793444091692014074085426151618528 : Int) * (25430474455727063192920026103148294784435281373303152541113507314527403090125231475830078125 : Int) = (64759858073885804352206019270533748689863181480365092269270052045742854985195767505405152 : Int) * 23972643910411348425625 * 1060812255450996674891023870240884170667489774605803870923915283203125 := rfl
  have hBridge23 : ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH2) = N3.frac (64759858073885804352206019270533748689863181480365092269270052045742854985195767505405152) (25430474455727063192920026103148294784435281373303152541113507314527403090125231475830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25430474455727063192920026103148294784435281373303152541113507314527403090125231475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25430474455727063192920026103148294784435281373303152541113507314527403090125231475830078125 + (64759858073885804352206019270533748689863181480365092269270052045742854985195767505405152 : Int) * 3) * (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 : Int) = (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581 : Int) * 3 * 25430474455727063192920026103148294784435281373303152541113507314527403090125231475830078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH2)) = N3.frac (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581) (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581 : Int) * 76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 = (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581 : Int) * 76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH2)) = q11EdgeS004G005082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 1 4 q11EdgeS004G005082P04LogH2 q11EdgeS004G005082P04LogH1 q11EdgeS004G005082P04LogH2_exact hBridge32
theorem q11EdgeS004G005082P04LogH0_exact : hsum (q11EdgeS004G005082P04LogY ^ 2) 0 6 = q11EdgeS004G005082P04LogH0 := by
  have hBridge1 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt2 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge6 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge8 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P04LogH0 = N3.frac (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468) (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P04LogH1 = N3.frac (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581) (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375) := rfl
  have hInt19 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302483883327622822809 : Int) * (25624754029948720605976644160959896030504870917744247817921317470664631655080818778346293581 : Int) * (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) = (2583691702764680516285342234521519851640669432723404488124886004610732354062985805029766232077214203643285696343 : Int) * 23972643910411348425625 * 76291423367181189578760078309444884353305844119909457623340521943582209270375694427490234375 := rfl
  have hBridge23 : ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH1) = N3.frac (2583691702764680516285342234521519851640669432723404488124886004610732354062985805029766232077214203643285696343) (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 + (2583691702764680516285342234521519851640669432723404488124886004610732354062985805029766232077214203643285696343 : Int) * 1) * (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) = (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468 : Int) * 1 * 609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH1)) = N3.frac (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468) (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468 : Int) * 609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 = (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468 : Int) * 609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P04LogY ^ 2) * q11EdgeS004G005082P04LogH1)) = q11EdgeS004G005082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 0 5 q11EdgeS004G005082P04LogH1 q11EdgeS004G005082P04LogH0 q11EdgeS004G005082P04LogH1_exact hBridge32
theorem q11EdgeS004G005082P04LogP0_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P04LogP0 := by
  have hBridge1 : q11EdgeS004G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P04LogP1_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P04LogP1 := by
  have hBridge1 : q11EdgeS004G005082P04LogP1 = N3.frac (302483883327622822809) (23972643910411348425625) := rfl
  have hBridge2 : q11EdgeS004G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt4 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge8 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge10 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (302483883327622822809 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 1 * 23972643910411348425625 := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogP0 * (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302483883327622822809 : Int) * 23972643910411348425625 = (302483883327622822809 : Int) * 23972643910411348425625 := rfl
  have hBridge19 : (q11EdgeS004G005082P04LogP0 * (q11EdgeS004G005082P04LogY ^ 2)) = q11EdgeS004G005082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 0 q11EdgeS004G005082P04LogP0 q11EdgeS004G005082P04LogP1 q11EdgeS004G005082P04LogP0_exact hBridge19
theorem q11EdgeS004G005082P04LogP2_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P04LogP2 := by
  have hBridge1 : q11EdgeS004G005082P04LogP2 = N3.frac (91496499672958936312711288719337410650481) (574687656055382306761063695914764166156640625) := rfl
  have hBridge2 : q11EdgeS004G005082P04LogP1 = N3.frac (302483883327622822809) (23972643910411348425625) := rfl
  have hBridge3 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt4 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge8 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge10 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge9.trans hBridge8
  have hInt11 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574687656055382306761063695914764166156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302483883327622822809 : Int) * (302483883327622822809 : Int) * (574687656055382306761063695914764166156640625 : Int) = (91496499672958936312711288719337410650481 : Int) * 23972643910411348425625 * 23972643910411348425625 := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogP1 * (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (91496499672958936312711288719337410650481) (574687656055382306761063695914764166156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574687656055382306761063695914764166156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574687656055382306761063695914764166156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91496499672958936312711288719337410650481 : Int) * 574687656055382306761063695914764166156640625 = (91496499672958936312711288719337410650481 : Int) * 574687656055382306761063695914764166156640625 := rfl
  have hBridge19 : (q11EdgeS004G005082P04LogP1 * (q11EdgeS004G005082P04LogY ^ 2)) = q11EdgeS004G005082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 1 q11EdgeS004G005082P04LogP1 q11EdgeS004G005082P04LogP2 q11EdgeS004G005082P04LogP1_exact hBridge19
theorem q11EdgeS004G005082P04LogP3_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P04LogP3 := by
  have hBridge1 : q11EdgeS004G005082P04LogP3 = N3.frac (27676216531961190655416164910071803519192569719150406093621129) (13776782538324632141441868444686807411266100968906543778232666015625) := rfl
  have hBridge2 : q11EdgeS004G005082P04LogP2 = N3.frac (91496499672958936312711288719337410650481) (574687656055382306761063695914764166156640625) := rfl
  have hBridge3 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt4 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge8 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge10 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge9.trans hBridge8
  have hInt11 : (574687656055382306761063695914764166156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13776782538324632141441868444686807411266100968906543778232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91496499672958936312711288719337410650481 : Int) * (302483883327622822809 : Int) * (13776782538324632141441868444686807411266100968906543778232666015625 : Int) = (27676216531961190655416164910071803519192569719150406093621129 : Int) * 574687656055382306761063695914764166156640625 * 23972643910411348425625 := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogP2 * (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (27676216531961190655416164910071803519192569719150406093621129) (13776782538324632141441868444686807411266100968906543778232666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13776782538324632141441868444686807411266100968906543778232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13776782538324632141441868444686807411266100968906543778232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27676216531961190655416164910071803519192569719150406093621129 : Int) * 13776782538324632141441868444686807411266100968906543778232666015625 = (27676216531961190655416164910071803519192569719150406093621129 : Int) * 13776782538324632141441868444686807411266100968906543778232666015625 := rfl
  have hBridge19 : (q11EdgeS004G005082P04LogP2 * (q11EdgeS004G005082P04LogY ^ 2)) = q11EdgeS004G005082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 2 q11EdgeS004G005082P04LogP2 q11EdgeS004G005082P04LogP3 q11EdgeS004G005082P04LogP2_exact hBridge19
theorem q11EdgeS004G005082P04LogP4_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P04LogP4 := by
  have hBridge1 : q11EdgeS004G005082P04LogP4 = N3.frac (8371609452403774739627834194330941709785211417232324196071973020394736011545531361) (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625) := rfl
  have hBridge2 : q11EdgeS004G005082P04LogP3 = N3.frac (27676216531961190655416164910071803519192569719150406093621129) (13776782538324632141441868444686807411266100968906543778232666015625) := rfl
  have hBridge3 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt4 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge8 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge10 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge9.trans hBridge8
  have hInt11 : (13776782538324632141441868444686807411266100968906543778232666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27676216531961190655416164910071803519192569719150406093621129 : Int) * (302483883327622822809 : Int) * (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 : Int) = (8371609452403774739627834194330941709785211417232324196071973020394736011545531361 : Int) * 13776782538324632141441868444686807411266100968906543778232666015625 * 23972643910411348425625 := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogP3 * (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (8371609452403774739627834194330941709785211417232324196071973020394736011545531361) (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8371609452403774739627834194330941709785211417232324196071973020394736011545531361 : Int) * 330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 = (8371609452403774739627834194330941709785211417232324196071973020394736011545531361 : Int) * 330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 := rfl
  have hBridge19 : (q11EdgeS004G005082P04LogP3 * (q11EdgeS004G005082P04LogY ^ 2)) = q11EdgeS004G005082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 3 q11EdgeS004G005082P04LogP3 q11EdgeS004G005082P04LogP4 q11EdgeS004G005082P04LogP3_exact hBridge19
theorem q11EdgeS004G005082P04LogP5_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P04LogP5 := by
  have hBridge1 : q11EdgeS004G005082P04LogP5 = N3.frac (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049) (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625) := rfl
  have hBridge2 : q11EdgeS004G005082P04LogP4 = N3.frac (8371609452403774739627834194330941709785211417232324196071973020394736011545531361) (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625) := rfl
  have hBridge3 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt4 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge8 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge10 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge9.trans hBridge8
  have hInt11 : (330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8371609452403774739627834194330941709785211417232324196071973020394736011545531361 : Int) * (302483883327622822809 : Int) * (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 : Int) = (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049 : Int) * 330265902022429392115844494846081750447211446406534448585889705383472767404223785400390625 * 23972643910411348425625 := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogP4 * (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049) (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049 : Int) * 7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 = (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049 : Int) * 7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 := rfl
  have hBridge19 : (q11EdgeS004G005082P04LogP4 * (q11EdgeS004G005082P04LogY ^ 2)) = q11EdgeS004G005082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 4 q11EdgeS004G005082P04LogP4 q11EdgeS004G005082P04LogP5 q11EdgeS004G005082P04LogP4_exact hBridge19
theorem q11EdgeS004G005082P04LogP6_exact : (q11EdgeS004G005082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P04LogP6 := by
  have hBridge1 : q11EdgeS004G005082P04LogP6 = N3.frac (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641) (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625) := rfl
  have hBridge2 : q11EdgeS004G005082P04LogP5 = N3.frac (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049) (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625) := rfl
  have hBridge3 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hInt4 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge8 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge10 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge9.trans hBridge8
  have hInt11 : (7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2532276936865327787350972672625239868276207233551434357539213265957169332204038296920467762320655613049 : Int) * (302483883327622822809 : Int) * (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 : Int) = (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641 : Int) * 7917346864934503009145448377763526482792742411926404001248543966830935890063098447122610500126972293853759765625 * 23972643910411348425625 := rfl
  have hBridge15 : (q11EdgeS004G005082P04LogP5 * (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641) (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641 : Int) * 189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 = (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641 : Int) * 189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 := rfl
  have hBridge19 : (q11EdgeS004G005082P04LogP5 * (q11EdgeS004G005082P04LogY ^ 2)) = q11EdgeS004G005082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04LogY ^ 2) 5 q11EdgeS004G005082P04LogP5 q11EdgeS004G005082P04LogP6 q11EdgeS004G005082P04LogP5_exact hBridge19
def q11EdgeS004G005082P04LogPositive : QI := ⟨((1010185056015 : Rat) / 1099511627776), ((1010185056019 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P04LogPositive_exact : logPos q11EdgeS004G005082P04LogArgument q11EdgeS004G005082P04LogK = q11EdgeS004G005082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P04LogArgument q11EdgeS004G005082P04LogK q11EdgeS004G005082P04LogDown q11EdgeS004G005082P04LogUp q11EdgeS004G005082P04LogY q11EdgeS004G005082P04LogH0 q11EdgeS004G005082P04LogP6 q11EdgeS004G005082P04LogPositive
    q11EdgeS004G005082P04LogDown_exact q11EdgeS004G005082P04LogUp_exact q11EdgeS004G005082P04LogY_exact q11EdgeS004G005082P04LogH0_exact q11EdgeS004G005082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P04LogDown = N3.frac (86111540539) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G005082P04LogUp = N3.frac (1377784648625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P04LogY = N3.frac (17392063803) (154831017275) := rfl
  have hBridge7 : q11EdgeS004G005082P04LogH0 = N3.frac (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468) (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125) := rfl
  have hBridge8 : q11EdgeS004G005082P04LogP6 = N3.frac (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641) (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (86111540539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86111540538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (154831017275 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154831017274 rfl
  have hInt15 : (0 : Int) * 154831017275 ≤ (17392063803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17392063803 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G005082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17392063803 : Int) * (612219400302721412220484867322313059026681835151056512584262771450592795888921566233470774741854080830382787649468 : Int) * (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) = (10647758871499328315872936716065658488132155556328303009724170534786316768272279980795214108446167028317936663712547855006804 : Int) * 154831017275 * 609635708599956731704199525087791539175041165718333108096137885445982063534858580428441008509776866626739501953125 := rfl
  have hBridge21 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0) = N3.frac (10647758871499328315872936716065658488132155556328303009724170534786316768272279980795214108446167028317936663712547855006804) (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10647758871499328315872936716065658488132155556328303009724170534786316768272279980795214108446167028317936663712547855006804 : Int) * (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) = (21295517742998656631745873432131316976264311112656606019448341069572633536544559961590428216892334056635873327425095710013608 : Int) * 1 * 94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) = N3.frac (21295517742998656631745873432131316976264311112656606019448341069572633536544559961590428216892334056635873327425095710013608) (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29386886375003564741374220708533167347286266647658863607020503694747399185119216233733461508161285645482538832661867200785709576308727264404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17392063803 : Int) * (765972961524001915375667063413562110579895806742704087436457211759700712395542332241102527309297541000983869821663795234641 : Int) * (29386886375003564741374220708533167347286266647658863607020503694747399185119216233733461508161285645482538832661867200785709576308727264404296875 : Int) = (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * 154831017275 * 189799737108286494279085144688965987724672893050711008493052631432098166359601064203067069257304184727559388391687922537326812744140625 := rfl
  have hBridge31 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) = N3.frac (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723) (29386886375003564741374220708533167347286266647658863607020503694747399185119216233733461508161285645482538832661867200785709576308727264404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (154831017275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17392063803 : Int) * (17392063803 : Int) * (23972643910411348425625 : Int) = (302483883327622822809 : Int) * 154831017275 * 154831017275 := rfl
  have hBridge36 : (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) = N3.frac (302483883327622822809) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G005082P04LogY ^ 2) = (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogY) := pow_two q11EdgeS004G005082P04LogY
  have hBridge38 : (q11EdgeS004G005082P04LogY ^ 2) = N3.frac (302483883327622822809) (23972643910411348425625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 23972643910411348425625 - (302483883327622822809 : Int) * 1) * (23972643910411348425625 : Int) = (23670160027083725602816 : Int) * 1 * 23972643910411348425625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2)) = N3.frac (23670160027083725602816) (23972643910411348425625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29386886375003564741374220708533167347286266647658863607020503694747399185119216233733461508161285645482538832661867200785709576308727264404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23972643910411348425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29016086243702312746123336386563322149968734376032374301069755599296484112179923064554731705414088839440174340577028373872640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23670160027083725602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * 23972643910411348425625 * (29016086243702312746123336386563322149968734376032374301069755599296484112179923064554731705414088839440174340577028373872640000000000000000000000 : Int) = (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * 29386886375003564741374220708533167347286266647658863607020503694747399185119216233733461508161285645482538832661867200785709576308727264404296875 * (23670160027083725602816 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))) = N3.frac (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723) (29016086243702312746123336386563322149968734376032374301069755599296484112179923064554731705414088839440174340577028373872640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29016086243702312746123336386563322149968734376032374301069755599296484112179923064554731705414088839440174340577028373872640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * (14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 : Int) = (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * 1 * 29016086243702312746123336386563322149968734376032374301069755599296484112179923064554731705414088839440174340577028373872640000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2)))) = N3.frac (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723) (14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G005082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G005082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G005082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1377784648625 : Int) * 68719476736 - (86111540539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G005082P04LogUp - q11EdgeS004G005082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1377784648624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86111540539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1377784648624 : Int) = (1 : Int) * 1099511627776 * (86111540539 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G005082P04LogUp - q11EdgeS004G005082P04LogDown) / q11EdgeS004G005082P04LogDown) = N3.frac (1) (1377784648624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((21295517742998656631745873432131316976264311112656606019448341069572633536544559961590428216892334056635873327425095710013608 : Int) * 14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 - (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * 94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375) * (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 : Int) = (252034156417163738192279239894739256703427596452894412226946907135126582343618189777292207745299113786013900134445625009453443627735528149340981393 : Int) * 94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 * 14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) = N3.frac (252034156417163738192279239894739256703427596452894412226946907135126582343618189777292207745299113786013900134445625009453443627735528149340981393) (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G005082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((252034156417163738192279239894739256703427596452894412226946907135126582343618189777292207745299113786013900134445625009453443627735528149340981393 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000) * (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 : Int) = (1026362263689362919018546509976704467899613765795472722805287623985010989681324972235615656892135353861721155283790718315951859799735123038341040273 : Int) * 1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogK : Rat) * L2.lo)) = N3.frac (1026362263689362919018546509976704467899613765795472722805287623985010989681324972235615656892135353861721155283790718315951859799735123038341040273) (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((21295517742998656631745873432131316976264311112656606019448341069572633536544559961590428216892334056635873327425095710013608 : Int) * 14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 + (13321850618198305428107808280574319202708889199961267093443754535204196694167825215124679134027852748200119949712222958336003627799723 : Int) * 94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375) * (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) = (50406831283843060637496355786133571835727208322022316232748188453503384108407927213638810565685662874530837891533688696341825192663854541604427747 : Int) * 94390516929696766790745456858914647693609637978171371243837567302268819958505836430997926689895684043080074803829193115234375 * 14508043121851156373061668193281661074984367188016187150534877799648242056089961532277365852707044419720087170288514186936320000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) = N3.frac (50406831283843060637496355786133571835727208322022316232748188453503384108407927213638810565685662874530837891533688696341825192663854541604427747) (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1377784648624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50406831283843060637496355786133571835727208322022316232748188453503384108407927213638810565685662874530837891533688696341825192663854541604427747 : Int) * 1377784648624 + (1 : Int) * 223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000) * (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) = (50406831284005222310802588563958848080795055241182082322070846694053686985647704624967728423484167456841600890180319886898497192663854541604427747 : Int) * 223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 * 1377784648624 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogUp - q11EdgeS004G005082P04LogDown) / q11EdgeS004G005082P04LogDown)) = N3.frac (50406831284005222310802588563958848080795055241182082322070846694053686985647704624967728423484167456841600890180319886898497192663854541604427747) (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G005082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((50406831284005222310802588563958848080795055241182082322070846694053686985647704624967728423484167456841600890180319886898497192663854541604427747 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000) * (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Int) = (205272452738445058476279466444428398128177438799874282018293749318726017735307298234747001180515200879580123354181027032261869769486216637883258851 : Int) * 223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogUp - q11EdgeS004G005082P04LogDown) / q11EdgeS004G005082P04LogDown)) + ((q11EdgeS004G005082P04LogK : Rat) * L2.hi)) = N3.frac (205272452738445058476279466444428398128177438799874282018293749318726017735307298234747001180515200879580123354181027032261869769486216637883258851) (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1010185056015 : Int) * 1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 ≤ (1026362263689362919018546509976704467899613765795472722805287623985010989681324972235615656892135353861721155283790718315951859799735123038341040273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877630223032376410322598083086008994667020832034127469466223237743584429283710519602685374976529050224908754905604601538012905525996049191401422848 rfl
  have hInt114 : (1026362263689362919018546509976704467899613765795472722805287623985010989681324972235615656892135353861721155283790718315951859799735123038341040273 : Int) * 1099511627776 < ((1010185056015 : Int)+1) * 1117119320382539040725748450882687902773796273477246410591185590572914638318927037985357170658442420318446712112215592394096640000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239489097350162630403150367796678908106775441443118941124962352829330209035216518382671795681913370093537957206610990856083734474003950808598577151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogK : Rat) * L2.lo))) = N3.frac (1010185056015) 1099511627776 := root129_rdn_cert (1010185056015 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1010185056019 : Int)-1) * 223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 < (205272452738445058476279466444428398128177438799874282018293749318726017735307298234747001180515200879580123354181027032261869769486216637883258851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134697011475105988617278949800902005982029139804198061571697473962468746280797170455533670615249733805168546672993095164000046714795886322569445375 rfl
  have hInt118 : (205272452738445058476279466444428398128177438799874282018293749318726017735307298234747001180515200879580123354181027032261869769486216637883258851 : Int) * 1099511627776 ≤ (1010185056019 : Int) * 223423864076507808145149690176537580554759254695449282118237118114582927663785407597071434131688484063689342422443118478819328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88726852601401819527870740375635574572730114891251220546539644152114181382988237141537763516438750258520795749450023314819281285204113677430554624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogUp - q11EdgeS004G005082P04LogDown) / q11EdgeS004G005082P04LogDown)) + ((q11EdgeS004G005082P04LogK : Rat) * L2.hi))) = N3.frac (1010185056019) 1099511627776 := root129_rup_cert (1010185056019 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G005082P04LogPositive.lo = N3.frac (1010185056015) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G005082P04LogPositive.hi = N3.frac (1010185056019) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1010185056015 : Int) * 1099511627776 = (1010185056015 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogK : Rat) * L2.lo))) = q11EdgeS004G005082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1010185056019 : Int) * 1099511627776 = (1010185056019 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P04LogY * q11EdgeS004G005082P04LogP6) / ((1 : Rat) - (q11EdgeS004G005082P04LogY ^ 2))))) + ((q11EdgeS004G005082P04LogUp - q11EdgeS004G005082P04LogDown) / q11EdgeS004G005082P04LogDown)) + ((q11EdgeS004G005082P04LogK : Rat) * L2.hi))) = q11EdgeS004G005082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G005082P04LogValue : QI := ⟨((1010185056015 : Rat) / 1099511627776), ((1010185056019 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P04LogValue_exact : logI q11EdgeS004G005082P04LogArgument = q11EdgeS004G005082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P04LogArgument q11EdgeS004G005082P04LogK q11EdgeS004G005082P04LogPositive q11EdgeS004G005082P04LogValue q11EdgeS004G005082P04LogK_exact q11EdgeS004G005082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P04LogArgument = N3.frac (117400784124188749733624224567930285922681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (117400784124188749733624224567930285922681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117400784124188749733624224567930285922680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P04LogPositive.lo = N3.frac (1010185056015) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082P04LogPositive.hi = N3.frac (1010185056019) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082P04LogValue.lo = N3.frac (1010185056015) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082P04LogValue.hi = N3.frac (1010185056019) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1010185056015 : Int) * 1099511627776 = (1010185056015 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082P04LogPositive.lo = q11EdgeS004G005082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1010185056019 : Int) * 1099511627776 = (1010185056019 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082P04LogPositive.hi = q11EdgeS004G005082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P04AtanMagnitude : Rat := ((316484203135245784459 : Rat) / 131295595090000000000)
def q11EdgeS004G005082P04AtanReduced : Rat := ((131295595090000000000 : Rat) / 316484203135245784459)
def q11EdgeS004G005082P04AtanRatio : Rat := ((-53893012955245784459 : Rat) / 764264001360491568918)
def q11EdgeS004G005082P04AtanDown : Rat := ((-77533410307 : Rat) / 1099511627776)
def q11EdgeS004G005082P04AtanUp : Rat := ((-38766705153 : Rat) / 549755813888)
def q11EdgeS004G005082P04AtanIndex : Nat := 2
theorem q11EdgeS004G005082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P04AtanArgument = q11EdgeS004G005082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P04AtanArgument = N3.frac (316484203135245784459) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (316484203135245784459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316484203135245784459 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P04AtanMagnitude = N3.frac (316484203135245784459) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316484203135245784459 : Int) * 131295595090000000000 = (316484203135245784459 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P04AtanArgument = q11EdgeS004G005082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P04AtanMagnitude = q11EdgeS004G005082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P04AtanMagnitude = N3.frac (316484203135245784459) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (316484203135245784459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185188608045245784458 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (316484203135245784459 : Int) = (131295595090000000000 : Int) * 1 * (316484203135245784459 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P04AtanMagnitude) = N3.frac (131295595090000000000) (316484203135245784459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P04AtanReduced = N3.frac (131295595090000000000) (316484203135245784459) := rfl
  have hInt14 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 316484203135245784459 = (131295595090000000000 : Int) * 316484203135245784459 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P04AtanMagnitude) = q11EdgeS004G005082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P04AtanIndex_exact : atIdx q11EdgeS004G005082P04AtanReduced = q11EdgeS004G005082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P04AtanReduced = N3.frac (131295595090000000000) (316484203135245784459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (316484203135245784459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316484203135245784458 rfl
  have hInt12 : (1 : Int) * 316484203135245784459 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 733880557584754215541 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (316484203135245784459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316484203135245784458 rfl
  have hInt24 : (3 : Int) * 316484203135245784459 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100912151314262646623 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (316484203135245784459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316484203135245784458 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (131295595090000000000 : Int) * 8 < (5 : Int) * 316484203135245784459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532056254956228922294 rfl
  have hBridge37 : q11EdgeS004G005082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G005082P04AtanIndex]
theorem q11EdgeS004G005082P04AtanRatio_exact : (q11EdgeS004G005082P04AtanReduced - (q11EdgeS004G005082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P04AtanReduced * ((q11EdgeS004G005082P04AtanIndex : Rat) / 4)) = q11EdgeS004G005082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P04AtanReduced = N3.frac (131295595090000000000) (316484203135245784459) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G005082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G005082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (632968406270491568918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 2 - (1 : Int) * 316484203135245784459) * (632968406270491568918 : Int) = (-53893012955245784459 : Int) * 316484203135245784459 * 2 := rfl
  have hBridge16 : (q11EdgeS004G005082P04AtanReduced - ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-53893012955245784459) (632968406270491568918) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (316484203135245784459 : Int) = (65647797545000000000 : Int) * 316484203135245784459 * 2 := rfl
  have hBridge22 : (q11EdgeS004G005082P04AtanReduced * ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (65647797545000000000) (316484203135245784459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 316484203135245784459 + (65647797545000000000 : Int) * 1) * (316484203135245784459 : Int) = (382132000680245784459 : Int) * 1 * 316484203135245784459 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P04AtanReduced * ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (382132000680245784459) (316484203135245784459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (632968406270491568918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (316484203135245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (764264001360491568918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (382132000680245784459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-53893012955245784459 : Int) * 316484203135245784459 * (764264001360491568918 : Int) = (-53893012955245784459 : Int) * 632968406270491568918 * (382132000680245784459 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P04AtanReduced - ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P04AtanReduced * ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-53893012955245784459) (764264001360491568918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P04AtanRatio = N3.frac (-53893012955245784459) (764264001360491568918) := rfl
  have hInt35 : (764264001360491568918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (764264001360491568918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-53893012955245784459 : Int) * 764264001360491568918 = (-53893012955245784459 : Int) * 764264001360491568918 := rfl
  have hBridge38 : ((q11EdgeS004G005082P04AtanReduced - ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P04AtanReduced * ((q11EdgeS004G005082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P04AtanDown_exact : rdn q11EdgeS004G005082P04AtanRatio = q11EdgeS004G005082P04AtanDown := by
  have hBridge1 : q11EdgeS004G005082P04AtanRatio = N3.frac (-53893012955245784459) (764264001360491568918) := rfl
  have hInt2 : 0 < (764264001360491568918 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77533410307 : Int) * 764264001360491568918 ≤ (-53893012955245784459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177250323456328504642 rfl
  have hInt4 : (-53893012955245784459 : Int) * 1099511627776 < ((-77533410307 : Int)+1) * 764264001360491568918 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587013677904163064275 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P04AtanRatio) = N3.frac (-77533410307) 1099511627776 := root129_rdn_cert (-77533410307 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77533410307 : Int) * 1099511627776 = (-77533410307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P04AtanRatio) = q11EdgeS004G005082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P04AtanUp_exact : rup q11EdgeS004G005082P04AtanRatio = q11EdgeS004G005082P04AtanUp := by
  have hBridge1 : q11EdgeS004G005082P04AtanRatio = N3.frac (-53893012955245784459) (764264001360491568918) := rfl
  have hInt2 : 0 < (764264001360491568918 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77533410306 : Int)-1) * 764264001360491568918 < (-53893012955245784459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177250323456328504641 rfl
  have hInt4 : (-53893012955245784459 : Int) * 1099511627776 ≤ (-77533410306 : Int) * 764264001360491568918 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587013677904163064276 rfl
  have hBridge5 : (rup q11EdgeS004G005082P04AtanRatio) = N3.frac (-77533410306) 1099511627776 := root129_rup_cert (-77533410306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P04AtanUp = N3.frac (-38766705153) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77533410306 : Int) * 549755813888 = (-38766705153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P04AtanRatio) = q11EdgeS004G005082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P04AtanH0 : Rat := ((8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G005082P04AtanH1 : Rat := ((2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G005082P04AtanH2 : Rat := ((1220092838459281479531508743743139227286670693346473392999861121345582057213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G005082P04AtanH3 : Rat := ((144131351055126656814781603716134471297572553696239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G005082P04AtanH4 : Rat := ((13244081148336418397259695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P04AtanP1 : Rat := ((6011429713833613834249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082P04AtanP2 : Rat := ((36137287204361684314439503305725319245394001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082P04AtanP3 : Rat := ((217236762077639074832332934810942542434209029853504197506312940249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082P04AtanP4 : Rat := ((1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082P04AtanP5 : Rat := ((7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082P04AtanP6 : Rat := ((47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082P04AtanH6_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 6 0 = q11EdgeS004G005082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P04AtanH5_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 5 1 = q11EdgeS004G005082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6011429713833613834249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH6)) = q11EdgeS004G005082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P04AtanDown ^ 2) 5 0 q11EdgeS004G005082P04AtanH6 q11EdgeS004G005082P04AtanH5 q11EdgeS004G005082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6be174592a7b741a : q11EdgeS004G005082P04AtanH4 = N3.frac (13244081148336418397259695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanH4_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 4 2 = q11EdgeS004G005082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH4 = N3.frac (13244081148336418397259695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6be174592a7b741a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6011429713833613834249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6011429713833613834249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH5) = N3.frac (-6011429713833613834249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6011429713833613834249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244081148336418397259695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH5)) = N3.frac (13244081148336418397259695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244081148336418397259695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244081148336418397259695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH5)) = q11EdgeS004G005082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P04AtanDown ^ 2) 4 1 q11EdgeS004G005082P04AtanH5 q11EdgeS004G005082P04AtanH4 q11EdgeS004G005082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d9c01f095c00e82 : q11EdgeS004G005082P04AtanH3 = N3.frac (144131351055126656814781603716134471297572553696239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanH3_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 3 3 = q11EdgeS004G005082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH3 = N3.frac (144131351055126656814781603716134471297572553696239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d9c01f095c00e82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P04AtanH4 = N3.frac (13244081148336418397259695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6be174592a7b741a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6011429713833613834249 : Int) * (13244081148336418397259695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-79615862947533155340456388968221092623538294055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH4) = N3.frac (-79615862947533155340456388968221092623538294055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-79615862947533155340456388968221092623538294055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144131351055126656814781603716134471297572553696239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH4)) = N3.frac (144131351055126656814781603716134471297572553696239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144131351055126656814781603716134471297572553696239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144131351055126656814781603716134471297572553696239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH4)) = q11EdgeS004G005082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P04AtanDown ^ 2) 3 2 q11EdgeS004G005082P04AtanH4 q11EdgeS004G005082P04AtanH3 q11EdgeS004G005082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a665a4873f59493 : q11EdgeS004G005082P04AtanH2 = N3.frac (1220092838459281479531508743743139227286670693346473392999861121345582057213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanH2_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 2 4 = q11EdgeS004G005082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH2 = N3.frac (1220092838459281479531508743743139227286670693346473392999861121345582057213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a665a4873f59493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P04AtanH3 = N3.frac (144131351055126656814781603716134471297572553696239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d9c01f095c00e82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6011429713833613834249 : Int) * (144131351055126656814781603716134471297572553696239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-866435486427772173943284854340660836355129437666108995682395230040689511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH3) = N3.frac (-866435486427772173943284854340660836355129437666108995682395230040689511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-866435486427772173943284854340660836355129437666108995682395230040689511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220092838459281479531508743743139227286670693346473392999861121345582057213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH3)) = N3.frac (1220092838459281479531508743743139227286670693346473392999861121345582057213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220092838459281479531508743743139227286670693346473392999861121345582057213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220092838459281479531508743743139227286670693346473392999861121345582057213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH3)) = q11EdgeS004G005082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P04AtanDown ^ 2) 2 3 q11EdgeS004G005082P04AtanH3 q11EdgeS004G005082P04AtanH2 q11EdgeS004G005082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc64a08c243a8e78 : q11EdgeS004G005082P04AtanH1 = N3.frac (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanH1_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 1 5 = q11EdgeS004G005082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH1 = N3.frac (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc64a08c243a8e78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P04AtanH2 = N3.frac (1220092838459281479531508743743139227286670693346473392999861121345582057213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a665a4873f59493
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6011429713833613834249 : Int) * (1220092838459281479531508743743139227286670693346473392999861121345582057213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7334502342749720095894100385670624606886540054475582199813664327891205385699289486758986216888037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH2) = N3.frac (-7334502342749720095894100385670624606886540054475582199813664327891205385699289486758986216888037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7334502342749720095894100385670624606886540054475582199813664327891205385699289486758986216888037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH2)) = N3.frac (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH2)) = q11EdgeS004G005082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P04AtanDown ^ 2) 1 4 q11EdgeS004G005082P04AtanH2 q11EdgeS004G005082P04AtanH1 q11EdgeS004G005082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3a0be9e68f9f44a : q11EdgeS004G005082P04AtanH0 = N3.frac (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanH0_exact : hsum (-q11EdgeS004G005082P04AtanDown ^ 2) 0 6 = q11EdgeS004G005082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge8 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (-6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P04AtanH0 = N3.frac (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3a0be9e68f9f44a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P04AtanH1 = N3.frac (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc64a08c243a8e78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6011429713833613834249 : Int) * (2459730524145901425070355970240162067759237183267458367089019392706772577890940545789762224194857243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14786497160874201167289548357839946615002607772384371506040389168808762179727017025682730639866632773924554562244419115507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH1) = N3.frac (-14786497160874201167289548357839946615002607772384371506040389168808762179727017025682730639866632773924554562244419115507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14786497160874201167289548357839946615002607772384371506040389168808762179727017025682730639866632773924554562244419115507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH1)) = N3.frac (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P04AtanDown ^ 2)) * q11EdgeS004G005082P04AtanH1)) = q11EdgeS004G005082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P04AtanDown ^ 2) 0 5 q11EdgeS004G005082P04AtanH1 q11EdgeS004G005082P04AtanH0 q11EdgeS004G005082P04AtanH1_exact hBridge33
theorem q11EdgeS004G005082P04AtanP0_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2739c38bab24e40a : q11EdgeS004G005082P04AtanP1 = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanP1_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP1 = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2739c38bab24e40a
  have hBridge2 : q11EdgeS004G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge10 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6011429713833613834249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04AtanP0 * (q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6011429713833613834249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6011429713833613834249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P04AtanP0 * (q11EdgeS004G005082P04AtanDown ^ 2)) = q11EdgeS004G005082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04AtanDown ^ 2) 0 q11EdgeS004G005082P04AtanP0 q11EdgeS004G005082P04AtanP1 q11EdgeS004G005082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77e3d07396ea25f6 : q11EdgeS004G005082P04AtanP2 = N3.frac (36137287204361684314439503305725319245394001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanP2_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP2 = N3.frac (36137287204361684314439503305725319245394001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77e3d07396ea25f6
  have hBridge2 : q11EdgeS004G005082P04AtanP1 = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2739c38bab24e40a
  have hBridge3 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge10 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6011429713833613834249 : Int) * (6011429713833613834249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36137287204361684314439503305725319245394001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04AtanP1 * (q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (36137287204361684314439503305725319245394001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36137287204361684314439503305725319245394001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36137287204361684314439503305725319245394001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P04AtanP1 * (q11EdgeS004G005082P04AtanDown ^ 2)) = q11EdgeS004G005082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04AtanDown ^ 2) 1 q11EdgeS004G005082P04AtanP1 q11EdgeS004G005082P04AtanP2 q11EdgeS004G005082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97bc079554b93c91 : q11EdgeS004G005082P04AtanP3 = N3.frac (217236762077639074832332934810942542434209029853504197506312940249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanP3_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP3 = N3.frac (217236762077639074832332934810942542434209029853504197506312940249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97bc079554b93c91
  have hBridge2 : q11EdgeS004G005082P04AtanP2 = N3.frac (36137287204361684314439503305725319245394001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77e3d07396ea25f6
  have hBridge3 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge10 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36137287204361684314439503305725319245394001 : Int) * (6011429713833613834249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (217236762077639074832332934810942542434209029853504197506312940249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04AtanP2 * (q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (217236762077639074832332934810942542434209029853504197506312940249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217236762077639074832332934810942542434209029853504197506312940249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (217236762077639074832332934810942542434209029853504197506312940249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P04AtanP2 * (q11EdgeS004G005082P04AtanDown ^ 2)) = q11EdgeS004G005082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04AtanDown ^ 2) 2 q11EdgeS004G005082P04AtanP2 q11EdgeS004G005082P04AtanP3 q11EdgeS004G005082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d87db7ebf6027104 : q11EdgeS004G005082P04AtanP4 = N3.frac (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanP4_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP4 = N3.frac (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d87db7ebf6027104
  have hBridge2 : q11EdgeS004G005082P04AtanP3 = N3.frac (217236762077639074832332934810942542434209029853504197506312940249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97bc079554b93c91
  have hBridge3 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge10 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217236762077639074832332934810942542434209029853504197506312940249 : Int) * (6011429713833613834249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04AtanP3 * (q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P04AtanP3 * (q11EdgeS004G005082P04AtanDown ^ 2)) = q11EdgeS004G005082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04AtanDown ^ 2) 3 q11EdgeS004G005082P04AtanP3 q11EdgeS004G005082P04AtanP4 q11EdgeS004G005082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_009cbdf4d584616a : q11EdgeS004G005082P04AtanP5 = N3.frac (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanP5_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP5 = N3.frac (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_009cbdf4d584616a
  have hBridge2 : q11EdgeS004G005082P04AtanP4 = N3.frac (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d87db7ebf6027104
  have hBridge3 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge10 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1305903526490522717512295166027518131710240288434472545259388254941085533040853726788001 : Int) * (6011429713833613834249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04AtanP4 * (q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P04AtanP4 * (q11EdgeS004G005082P04AtanDown ^ 2)) = q11EdgeS004G005082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04AtanDown ^ 2) 4 q11EdgeS004G005082P04AtanP4 q11EdgeS004G005082P04AtanP5 q11EdgeS004G005082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14a25a9807d5387c : q11EdgeS004G005082P04AtanP6 = N3.frac (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanP6_exact : (q11EdgeS004G005082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P04AtanP6 = N3.frac (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14a25a9807d5387c
  have hBridge2 : q11EdgeS004G005082P04AtanP5 = N3.frac (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_009cbdf4d584616a
  have hBridge3 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77533410307 : Int) * (-77533410307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6011429713833613834249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P04AtanDown ^ 2) = (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanDown) := pow_two q11EdgeS004G005082P04AtanDown
  have hBridge10 : (q11EdgeS004G005082P04AtanDown ^ 2) = N3.frac (6011429713833613834249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7850347262545230122831971789189754144761613411885020910754000195997661469261826766900623314821819596776046249 : Int) * (6011429713833613834249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P04AtanP5 * (q11EdgeS004G005082P04AtanDown ^ 2)) = N3.frac (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P04AtanP5 * (q11EdgeS004G005082P04AtanDown ^ 2)) = q11EdgeS004G005082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P04AtanDown ^ 2) 5 q11EdgeS004G005082P04AtanP5 q11EdgeS004G005082P04AtanP6 q11EdgeS004G005082P04AtanP5_exact hBridge19
def q11EdgeS004G005082P04AtanSeries : QI := ⟨((-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283 : Rat) / (45045 * 2 ^ 520)), ((-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G005082P04AtanShifted : QI := ⟨((5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G005082P04AtanPositive : QI := ⟨((3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082P04AtanValue : QI := ⟨((1294728168649 : Rat) / 1099511627776), ((1294728168651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18eb4347aa0c8e8a : q11EdgeS004G005082P04AtanSeries.lo = N3.frac (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3294765ae32d2e4c : q11EdgeS004G005082P04AtanSeries.hi = N3.frac (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanSeries_exact : atser q11EdgeS004G005082P04AtanRatio = q11EdgeS004G005082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P04AtanRatio q11EdgeS004G005082P04AtanDown q11EdgeS004G005082P04AtanUp q11EdgeS004G005082P04AtanH0 q11EdgeS004G005082P04AtanP6 q11EdgeS004G005082P04AtanSeries
    q11EdgeS004G005082P04AtanDown_exact q11EdgeS004G005082P04AtanUp_exact q11EdgeS004G005082P04AtanH0_exact q11EdgeS004G005082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P04AtanDown = N3.frac (-77533410307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P04AtanUp = N3.frac (-38766705153) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082P04AtanH0 = N3.frac (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3a0be9e68f9f44a
  have hBridge7 : q11EdgeS004G005082P04AtanP6 = N3.frac (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14a25a9807d5387c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-77533410307 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77533410306 rfl
  have hBridge11 : q11EdgeS004G005082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-77533410307 : Int) * (8932709330410264061990470382632596197937427964380875100452194281244535248108627722366038418475810953151479936323325645432333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-692583417667866236162523623300584367847330789474598170387079820446211505993130278904920937541810420185258448627234640282080674893256231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanH0) = N3.frac (-692583417667866236162523623300584367847330789474598170387079820446211505993130278904920937541810420185258448627234640282080674893256231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082P04AtanDown) = N3.frac (77533410307) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-77533410307) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (77533410307 : Int) * (47191810797976766448531225269393073502536337847665290396885853199971349975835889684433974179786487388201864694216243569587444182001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) = N3.frac (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) / (13 : Rat)) = N3.frac (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-692583417667866236162523623300584367847330789474598170387079820446211505993130278904920937541810420185258448627234640282080674893256231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanH0) - (((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) / (13 : Rat))) = N3.frac (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-692583417667866236162523623300584367847330789474598170387079820446211505993130278904920937541810420185258448627234640282080674893256231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3658942029729845718507082686313299776735959487520206222344057731197147598321178570199608071132029512323735966279165102465073616478543517284307 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10884665686123128363136793177547260203907514142757707977955160844306626634624017994604969798141044701669273351214867572994587368666282284929747194189655590250773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanH0) + (((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) / (13 : Rat))) = N3.frac (-10884665686123128363136793177547260203907514142757707977955160844306626634624017994604969798141044701669273351214867572994587368666282284929747194189655590250773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38766705153 : Int) * 1099511627776 - (-77533410307 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G005082P04AtanUp - q11EdgeS004G005082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10884665686123128363136793177547260203907514142757707977955160844306626634624017994604969798141044701669273351214867572994587368666282284929747194189655590250773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanH0) + (((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P04AtanUp - q11EdgeS004G005082P04AtanDown)) = N3.frac (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082P04AtanSeries.lo = N3.frac (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18eb4347aa0c8e8a
  have hBridge53 : q11EdgeS004G005082P04AtanSeries.hi = N3.frac (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3294765ae32d2e4c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanH0) - (((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) / (13 : Rat))) = q11EdgeS004G005082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082P04AtanDown * q11EdgeS004G005082P04AtanH0) + (((-q11EdgeS004G005082P04AtanDown) * q11EdgeS004G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P04AtanUp - q11EdgeS004G005082P04AtanDown)) = q11EdgeS004G005082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d2462096e9752def : q11EdgeS004G005082P04AtanShifted.lo = N3.frac (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57c1da18d1b99a61 : q11EdgeS004G005082P04AtanShifted.hi = N3.frac (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanShifted_exact : atanS q11EdgeS004G005082P04AtanReduced = q11EdgeS004G005082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P04AtanReduced q11EdgeS004G005082P04AtanRatio q11EdgeS004G005082P04AtanIndex q11EdgeS004G005082P04AtanSeries q11EdgeS004G005082P04AtanShifted
    q11EdgeS004G005082P04AtanIndex_exact q11EdgeS004G005082P04AtanRatio_exact q11EdgeS004G005082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P04AtanSeries.lo = N3.frac (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18eb4347aa0c8e8a
  have hBridge9 : q11EdgeS004G005082P04AtanSeries.hi = N3.frac (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3294765ae32d2e4c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10884665686123153719605059205378089457990530293925160758154409359335747478944095190837826163908536184953206296179387976484833683280442367889909390496230370498283 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G005082P04AtanSeries.lo) = N3.frac (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10884665685982509199687809307484676156691480966515262374618817218816175909377693124629833455782725513256778355373973168882223607337956830865273653378033749272853 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G005082P04AtanSeries.hi) = N3.frac (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P04AtanShifted.lo = N3.frac (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2462096e9752def
  have hBridge21 : q11EdgeS004G005082P04AtanShifted.hi = N3.frac (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57c1da18d1b99a61
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G005082P04AtanSeries.lo) = q11EdgeS004G005082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G005082P04AtanSeries.hi) = q11EdgeS004G005082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1c4b05da10ddbbd4 : q11EdgeS004G005082P04AtanPositive.lo = N3.frac (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a72bd2bb64c03f03 : q11EdgeS004G005082P04AtanPositive.hi = N3.frac (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P04AtanPositive_exact : atanP q11EdgeS004G005082P04AtanMagnitude = q11EdgeS004G005082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P04AtanMagnitude q11EdgeS004G005082P04AtanReduced q11EdgeS004G005082P04AtanShifted q11EdgeS004G005082P04AtanPositive
    q11EdgeS004G005082P04AtanReduced_exact q11EdgeS004G005082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P04AtanMagnitude = N3.frac (316484203135245784459) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (316484203135245784459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185188608045245784458 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P04AtanShifted.lo = N3.frac (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2462096e9752def
  have hBridge24 : q11EdgeS004G005082P04AtanShifted.hi = N3.frac (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57c1da18d1b99a61
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1159687163417077642053427835400432681403095725421837343583644963444884644259891824827528125113717827234594639744016311482657769818224760208514085323089949467484704197855564031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P04AtanShifted.hi) = N3.frac (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5798435817071975303613557338089799881757917020877763429356256681670390975124695552449227090977497562445331302442442891468513627064699377381359716367177782373920761193880382213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P04AtanShifted.lo) = N3.frac (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P04AtanPositive.lo = N3.frac (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c4b05da10ddbbd4
  have hBridge46 : q11EdgeS004G005082P04AtanPositive.hi = N3.frac (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a72bd2bb64c03f03
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P04AtanShifted.hi) = q11EdgeS004G005082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P04AtanShifted.lo) = q11EdgeS004G005082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P04AtanValue_exact : atanI q11EdgeS004G005082P04AtanArgument = q11EdgeS004G005082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P04AtanArgument q11EdgeS004G005082P04AtanMagnitude q11EdgeS004G005082P04AtanPositive q11EdgeS004G005082P04AtanValue
    q11EdgeS004G005082P04AtanMagnitude_exact q11EdgeS004G005082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P04AtanArgument = N3.frac (316484203135245784459) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (316484203135245784459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316484203135245784459 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P04AtanPositive.lo = N3.frac (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c4b05da10ddbbd4
  have hBridge10 : q11EdgeS004G005082P04AtanPositive.hi = N3.frac (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a72bd2bb64c03f03
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1294728168649 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70786905225617820121708052925498531037228865270430606786312390929295389099468219185449302747771372490950938877381371360120224992815357162909835325265621434081172486331826176 rfl
  have hInt13 : (3472587432275021743941165890172647009982790837364547967993911501889638786577048505694193064426259643062740725455554307399388073273721658872906669072633039361212279748573638401 : Int) * 1099511627776 < ((1294728168649 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2878210693428016390573174544946485545194743954009766462059184802588511548081503087308888723428635682686282874853137496612083601429372793438833835180003216965918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P04AtanPositive.lo) = N3.frac (1294728168649) 1099511627776 := root129_rdn_cert (1294728168649 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1294728168651 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356593441808655440577676768139106425625666331109917336525824474274700245987808189275203608222354131030335912358488777440088825963540146596320404063499195005000089241839992831 rfl
  have hInt17 : (17362937161388521626433136229741939430438887858000962730437324965484231105781143529997324030151914071703703974209820379321146433738295689725049151271991865534607750300897350907 : Int) * 1099511627776 ≤ (1294728168651 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14388394551459515612896736221220813955534197765291068007701661493314334439917048343196486522659681144855833156294105562420930306147400606412397948462844996994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G005082P04AtanPositive.hi) = N3.frac (1294728168651) 1099511627776 := root129_rup_cert (1294728168651 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P04AtanValue.lo = N3.frac (1294728168649) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P04AtanValue.hi = N3.frac (1294728168651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1294728168649 : Int) * 1099511627776 = (1294728168649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P04AtanPositive.lo) = q11EdgeS004G005082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1294728168651 : Int) * 1099511627776 = (1294728168651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P04AtanPositive.hi) = q11EdgeS004G005082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P04 : EV := ⟨⟨((-83775987037 : Rat) / 1099511627776), ((-10471998379 : Rat) / 137438953472)⟩, ⟨((1010185056015 : Rat) / 2199023255552), ((1010185056019 : Rat) / 2199023255552)⟩, ⟨((1294728168649 : Rat) / 1099511627776), ((1294728168651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P04AtU_exact : edge q11EdgeS004G005082P04U q11EdgeS004G005082Y = q11EdgeS004G005082P04 := by
  refine q11Edge082_exact q11EdgeS004G005082P04U q11EdgeS004G005082Y q11EdgeS004G005082P04LogArgument q11EdgeS004G005082P04AtanArgument q11EdgeS004G005082P04LogValue q11EdgeS004G005082P04AtanValue q11EdgeS004G005082P04
    q11EdgeS004G005082P04LogArgument_exact q11EdgeS004G005082P04AtanArgument_exact q11EdgeS004G005082P04LogValue_exact q11EdgeS004G005082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P04U = N3.frac (316484203135245784459) (216436121822655205000) := rfl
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
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (316484203135245784459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316484203135245784459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P04LogValue.lo = N3.frac (1010185056015) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082P04LogValue.hi = N3.frac (1010185056019) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1010185056015 : Int) * (2199023255552 : Int) = (1010185056015 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) = N3.frac (1010185056015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1010185056019 : Int) * (2199023255552 : Int) = (1010185056019 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) = N3.frac (1010185056019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P04AtanValue.lo = N3.frac (1294728168649) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P04AtanValue.hi = N3.frac (1294728168651) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1010185056015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1188838199537 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1188838199537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (316484203135245784459 : Int) * (-1188838199537 : Int) * (475948065229504520887897948160000 : Int) = (-376248510237207768902206735595483 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) - (1 : Rat))) = N3.frac (-376248510237207768902206735595483) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1294728168649 : Int) * (371834425960550406943670272 : Int) = (265612664660244275520953125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.lo) = N3.frac (265612664660244275520953125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-376248510237207768902206735595483 : Int) * 371834425960550406943670272 + (265612664660244275520953125 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (-36264299472095096235386735595483 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.lo)) = N3.frac (-36264299472095096235386735595483) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1010185056019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1188838199533 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1188838199533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (316484203135245784459 : Int) * (-1188838199533 : Int) * (475948065229504520887897948160000 : Int) = (-376248510235941832089665752457647 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) - (1 : Rat))) = N3.frac (-376248510235941832089665752457647) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1294728168651 : Int) * (371834425960550406943670272 : Int) = (265612664660654574255609375 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.hi) = N3.frac (265612664660654574255609375) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-376248510235941832089665752457647 : Int) * 371834425960550406943670272 + (265612664660654574255609375 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (-36264299470303977042485752457647 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.hi)) = N3.frac (-36264299470303977042485752457647) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-83775987037 : Int) * 475948065229504520887897948160000 ≤ (-36264299472095096235386735595483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232584420999994927762623998984192 rfl
  have hInt80 : (-36264299472095096235386735595483 : Int) * 1099511627776 < ((-83775987037 : Int)+1) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243363644229509593125273949175807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.lo))) = N3.frac (-83775987037) 1099511627776 := root129_rdn_cert (-83775987037 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-83775987032 : Int)-1) * 475948065229504520887897948160000 < (-36264299470303977042485752457647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298148539409372157683820740476927 rfl
  have hInt84 : (-36264299470303977042485752457647 : Int) * 1099511627776 ≤ (-83775987032 : Int) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177799525820132363204077207683072 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.hi))) = N3.frac (-83775987032) 1099511627776 := root129_rup_cert (-83775987032 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P04.g.lo = N3.frac (-83775987037) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-83775987037 : Int) * 1099511627776 = (-83775987037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.lo))) = q11EdgeS004G005082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P04.g.hi = N3.frac (-10471998379) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-83775987032 : Int) * 137438953472 = (-10471998379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P04AtanValue.hi))) = q11EdgeS004G005082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P04.l.lo = N3.frac (1010185056015) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1010185056015 : Int) * 2199023255552 = (1010185056015 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.lo) = q11EdgeS004G005082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P04.l.hi = N3.frac (1010185056019) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1010185056019 : Int) * 2199023255552 = (1010185056019 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P04LogValue.hi) = q11EdgeS004G005082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P04.a.lo = N3.frac (1294728168649) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1294728168649 : Int) * 1099511627776 = (1294728168649 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P04AtanValue.lo = q11EdgeS004G005082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P04.a.hi = N3.frac (1294728168651) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1294728168651 : Int) * 1099511627776 = (1294728168651 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P04AtanValue.hi = q11EdgeS004G005082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P04_exact : edge (q11EdgeS004G005082X - pinnedEdge 4) q11EdgeS004G005082Y = q11EdgeS004G005082P04 := by
  rw [q11EdgeS004G005082P04U_exact]
  exact q11EdgeS004G005082P04AtU_exact

end Li2Lean.P0.Q11Data
end
