/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G022.Coordinates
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
def q11EdgeS001G022082F04U : Rat := ((2161378418687745987181 : Rat) / 313219209776942845000)
def q11EdgeS001G022082F04LogArgument : Rat := ((4672735296266412008698886912199568216326761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082F04AtanArgument : Rat := ((2161378418687745987181 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082F04U_exact : q11EdgeS001G022082X + frequencyEdge 4 = q11EdgeS001G022082F04U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 2 + (9 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (2161378418687745987181 : Int) * 313219209776942845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G022082X + frequencyEdge 4) = N3.frac (2161378418687745987181) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082F04U = N3.frac (2161378418687745987181) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2161378418687745987181 : Int) * 313219209776942845000 = (2161378418687745987181 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X + frequencyEdge 4) = q11EdgeS001G022082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082F04LogArgument_exact : q11EdgeS001G022082F04U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082F04LogArgument := by
  have hBridge1 : q11EdgeS001G022082F04U = N3.frac (2161378418687745987181) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161378418687745987181 : Int) * (2161378418687745987181 : Int) * (98106273373292528301859394396694025000000 : Int) = (4671556668769141391991230662199568216326761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082F04U * q11EdgeS001G022082F04U) = N3.frac (4671556668769141391991230662199568216326761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04U ^ 2) = (q11EdgeS001G022082F04U * q11EdgeS001G022082F04U) := pow_two q11EdgeS001G022082F04U
  have hBridge8 : (q11EdgeS001G022082F04U ^ 2) = N3.frac (4671556668769141391991230662199568216326761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4671556668769141391991230662199568216326761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (4672735296266412008698886912199568216326761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082F04U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (4672735296266412008698886912199568216326761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082F04LogArgument = N3.frac (4672735296266412008698886912199568216326761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4672735296266412008698886912199568216326761 : Int) * 98106273373292528301859394396694025000000 = (4672735296266412008698886912199568216326761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082F04U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082F04AtanArgument_exact : q11EdgeS001G022082F04U / q11EdgeS001G022082Y = q11EdgeS001G022082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G022082F04U = N3.frac (2161378418687745987181) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2161378418687745987181 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (2161378418687745987181 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082F04U / q11EdgeS001G022082Y) = N3.frac (2161378418687745987181) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082F04AtanArgument = N3.frac (2161378418687745987181) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2161378418687745987181 : Int) * 34331144712500000000 = (2161378418687745987181 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082F04U / q11EdgeS001G022082Y) = q11EdgeS001G022082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082F04LogK : Int := 6
def q11EdgeS001G022082F04LogDown : Rat := ((818265523305 : Rat) / 1099511627776)
def q11EdgeS001G022082F04LogUp : Rat := ((409132761653 : Rat) / 549755813888)
def q11EdgeS001G022082F04LogY : Rat := ((-281246104471 : Rat) / 1917777151081)
theorem q11EdgeS001G022082F04LogK_exact : logRed q11EdgeS001G022082F04LogArgument = q11EdgeS001G022082F04LogK := by
  have hBridge1 : q11EdgeS001G022082F04LogArgument = N3.frac (4672735296266412008698886912199568216326761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9287869839440097411089222286112156845159 : Int) * 4672735296266412008698886912199568216326761 + (442374944370221205626469989642036121584929 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082F04LogArgument.num = (4672735296266412008698886912199568216326761 : Int) ∧ q11EdgeS001G022082F04LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (-9287869839440097411089222286112156845159) (442374944370221205626469989642036121584929) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4672735296266412008698886912199568216326761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4672735296266412008698886912199568216326761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4672735296266412008698886912199568216326761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3139400747945360905659500620694208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4672735296266412008698886912199568216326761 : Int) * 1 * (3139400747945360905659500620694208800000000 : Int) = (4672735296266412008698886912199568216326761 : Int) * 98106273373292528301859394396694025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082F04LogArgument / pow2z (5 : Int)) = N3.frac (4672735296266412008698886912199568216326761) (3139400747945360905659500620694208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3139400747945360905659500620694208800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139400747945360905659500620694208799999999 rfl
  have hInt41 : (4 : Int) * 3139400747945360905659500620694208800000000 < (4672735296266412008698886912199568216326761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1460602897017792403458658253821869448980282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G022082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4672735296266412008698886912199568216326761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G022082F04LogDown_exact : rdn (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK) = q11EdgeS001G022082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogArgument = N3.frac (4672735296266412008698886912199568216326761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6278801495890721811319001241388417600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4672735296266412008698886912199568216326761 : Int) * 1 * (6278801495890721811319001241388417600000000 : Int) = (4672735296266412008698886912199568216326761 : Int) * 98106273373292528301859394396694025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK) = N3.frac (4672735296266412008698886912199568216326761) (6278801495890721811319001241388417600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6278801495890721811319001241388417600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818265523305 : Int) * 6278801495890721811319001241388417600000000 ≤ (4672735296266412008698886912199568216326761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1013993006466997597251489867917718619713536 rfl
  have hInt18 : (4672735296266412008698886912199568216326761 : Int) * 1099511627776 < ((818265523305 : Int)+1) * 6278801495890721811319001241388417600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5264808489423724214067511373470698980286463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK)) = N3.frac (818265523305) 1099511627776 := root129_rdn_cert (818265523305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F04LogDown = N3.frac (818265523305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818265523305 : Int) * 1099511627776 = (818265523305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK)) = q11EdgeS001G022082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F04LogUp_exact : rup (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK) = q11EdgeS001G022082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogArgument = N3.frac (4672735296266412008698886912199568216326761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6278801495890721811319001241388417600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4672735296266412008698886912199568216326761 : Int) * 1 * (6278801495890721811319001241388417600000000 : Int) = (4672735296266412008698886912199568216326761 : Int) * 98106273373292528301859394396694025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK) = N3.frac (4672735296266412008698886912199568216326761) (6278801495890721811319001241388417600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6278801495890721811319001241388417600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818265523306 : Int)-1) * 6278801495890721811319001241388417600000000 < (4672735296266412008698886912199568216326761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1013993006466997597251489867917718619713535 rfl
  have hInt18 : (4672735296266412008698886912199568216326761 : Int) * 1099511627776 ≤ (818265523306 : Int) * 6278801495890721811319001241388417600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5264808489423724214067511373470698980286464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK)) = N3.frac (818265523306) 1099511627776 := root129_rup_cert (818265523306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F04LogUp = N3.frac (409132761653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818265523306 : Int) * 549755813888 = (409132761653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082F04LogArgument / pow2z q11EdgeS001G022082F04LogK)) = q11EdgeS001G022082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F04LogY_exact : logCoordinate q11EdgeS001G022082F04LogDown = q11EdgeS001G022082F04LogY := by
  have hBridge1 : q11EdgeS001G022082F04LogDown = N3.frac (818265523305) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818265523305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281246104471 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082F04LogDown - (1 : Rat)) = N3.frac (-281246104471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818265523305 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917777151081 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082F04LogDown + (1 : Rat)) = N3.frac (1917777151081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281246104471 : Int) * 1099511627776 * (1917777151081 : Int) = (-281246104471 : Int) * 1099511627776 * (1917777151081 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082F04LogDown - (1 : Rat)) / (q11EdgeS001G022082F04LogDown + (1 : Rat))) = N3.frac (-281246104471) (1917777151081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082F04LogDown = ((q11EdgeS001G022082F04LogDown - (1 : Rat)) / (q11EdgeS001G022082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082F04LogDown = N3.frac (-281246104471) (1917777151081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt23 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281246104471 : Int) * 1917777151081 = (-281246104471 : Int) * 1917777151081 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082F04LogDown = q11EdgeS001G022082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082F04LogH0 : Rat := ((2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788 : Rat) / 2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465)
def q11EdgeS001G022082F04LogH1 : Rat := ((214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803 : Rat) / 633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065)
def q11EdgeS001G022082F04LogH2 : Rat := ((35015056102754833253725034018899419125602189726208946229643508888356111640928 : Rat) / 172382065062697450707007478700885266479147604782264585374460506778760364196665)
def q11EdgeS001G022082F04LogH3 : Rat := ((1361940256915215332720089404041369072998422160631759 : Rat) / 9374018249809518073210327799939917293655980395629653)
def q11EdgeS001G022082F04LogH4 : Rat := ((41168455554812937509862740 : Rat) / 364109050919627313247387539)
def q11EdgeS001G022082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F04LogP1 : Rat := ((79099371280112646189841 : Rat) / 3677869201208356699468561)
def q11EdgeS001G022082F04LogP2 : Rat := ((6256710536909109323987033935497045694611605281 : Rat) / 13526721861196995776638279653592954247699827410721)
def q11EdgeS001G022082F04LogP3 : Rat := ((494901869751166576635081055736112455340929371076637600279245284150321 : Rat) / 49749513726608210882253240606316094221976220716382275721345023601373842481)
def q11EdgeS001G022082F04LogP4 : Rat := ((39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961 : Rat) / 182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841)
def q11EdgeS001G022082F04LogP5 : Rat := ((3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201 : Rat) / 672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801)
def q11EdgeS001G022082F04LogP6 : Rat := ((244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041 : Rat) / 2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361)
theorem q11EdgeS001G022082F04LogH6_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 6 0 = q11EdgeS001G022082F04LogH6 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082F04LogH5_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 5 1 = q11EdgeS001G022082F04LogH5 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79099371280112646189841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3677869201208356699468561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH6)) = q11EdgeS001G022082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 5 0 q11EdgeS001G022082F04LogH6 q11EdgeS001G022082F04LogH5 q11EdgeS001G022082F04LogH6_exact hBridge32
theorem q11EdgeS001G022082F04LogH4_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 4 2 = q11EdgeS001G022082F04LogH4 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH4 = N3.frac (41168455554812937509862740) (364109050919627313247387539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40456561213291923694154171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79099371280112646189841 : Int) * (1 : Int) * (40456561213291923694154171 : Int) = (79099371280112646189841 : Int) * 3677869201208356699468561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH5) = N3.frac (79099371280112646189841) (40456561213291923694154171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40456561213291923694154171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364109050919627313247387539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40456561213291923694154171 + (79099371280112646189841 : Int) * 9) * (364109050919627313247387539 : Int) = (41168455554812937509862740 : Int) * 9 * 40456561213291923694154171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH5)) = N3.frac (41168455554812937509862740) (364109050919627313247387539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364109050919627313247387539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364109050919627313247387539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41168455554812937509862740 : Int) * 364109050919627313247387539 = (41168455554812937509862740 : Int) * 364109050919627313247387539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH5)) = q11EdgeS001G022082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 4 1 q11EdgeS001G022082F04LogH5 q11EdgeS001G022082F04LogH4 q11EdgeS001G022082F04LogH5_exact hBridge32
theorem q11EdgeS001G022082F04LogH3_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 3 3 = q11EdgeS001G022082F04LogH3 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH3 = N3.frac (1361940256915215332720089404041369072998422160631759) (9374018249809518073210327799939917293655980395629653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F04LogH4 = N3.frac (41168455554812937509862740) (364109050919627313247387539) := rfl
  have hInt19 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364109050919627313247387539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1339145464258502581887189685705702470522282913661379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79099371280112646189841 : Int) * (41168455554812937509862740 : Int) * (1339145464258502581887189685705702470522282913661379 : Int) = (3256398950958964404699959762238086068019892424340 : Int) * 3677869201208356699468561 * 364109050919627313247387539 := rfl
  have hBridge23 : ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH4) = N3.frac (3256398950958964404699959762238086068019892424340) (1339145464258502581887189685705702470522282913661379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339145464258502581887189685705702470522282913661379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9374018249809518073210327799939917293655980395629653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1339145464258502581887189685705702470522282913661379 + (3256398950958964404699959762238086068019892424340 : Int) * 7) * (9374018249809518073210327799939917293655980395629653 : Int) = (1361940256915215332720089404041369072998422160631759 : Int) * 7 * 1339145464258502581887189685705702470522282913661379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH4)) = N3.frac (1361940256915215332720089404041369072998422160631759) (9374018249809518073210327799939917293655980395629653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9374018249809518073210327799939917293655980395629653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9374018249809518073210327799939917293655980395629653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1361940256915215332720089404041369072998422160631759 : Int) * 9374018249809518073210327799939917293655980395629653 = (1361940256915215332720089404041369072998422160631759 : Int) * 9374018249809518073210327799939917293655980395629653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH4)) = q11EdgeS001G022082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 3 2 q11EdgeS001G022082F04LogH4 q11EdgeS001G022082F04LogH3 q11EdgeS001G022082F04LogH4_exact hBridge32
theorem q11EdgeS001G022082F04LogH2_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 2 4 = q11EdgeS001G022082F04LogH2 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH2 = N3.frac (35015056102754833253725034018899419125602189726208946229643508888356111640928) (172382065062697450707007478700885266479147604782264585374460506778760364196665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F04LogH3 = N3.frac (1361940256915215332720089404041369072998422160631759) (9374018249809518073210327799939917293655980395629653) := rfl
  have hInt19 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9374018249809518073210327799939917293655980395629653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34476413012539490141401495740177053295829520956452917074892101355752072839333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79099371280112646189841 : Int) * (1361940256915215332720089404041369072998422160631759 : Int) * (34476413012539490141401495740177053295829520956452917074892101355752072839333 : Int) = (107728618043068622464707655744473165954533753951205830950281506520807760319 : Int) * 3677869201208356699468561 * 9374018249809518073210327799939917293655980395629653 := rfl
  have hBridge23 : ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH3) = N3.frac (107728618043068622464707655744473165954533753951205830950281506520807760319) (34476413012539490141401495740177053295829520956452917074892101355752072839333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34476413012539490141401495740177053295829520956452917074892101355752072839333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172382065062697450707007478700885266479147604782264585374460506778760364196665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34476413012539490141401495740177053295829520956452917074892101355752072839333 + (107728618043068622464707655744473165954533753951205830950281506520807760319 : Int) * 5) * (172382065062697450707007478700885266479147604782264585374460506778760364196665 : Int) = (35015056102754833253725034018899419125602189726208946229643508888356111640928 : Int) * 5 * 34476413012539490141401495740177053295829520956452917074892101355752072839333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH3)) = N3.frac (35015056102754833253725034018899419125602189726208946229643508888356111640928) (172382065062697450707007478700885266479147604782264585374460506778760364196665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172382065062697450707007478700885266479147604782264585374460506778760364196665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172382065062697450707007478700885266479147604782264585374460506778760364196665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35015056102754833253725034018899419125602189726208946229643508888356111640928 : Int) * 172382065062697450707007478700885266479147604782264585374460506778760364196665 = (35015056102754833253725034018899419125602189726208946229643508888356111640928 : Int) * 172382065062697450707007478700885266479147604782264585374460506778760364196665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH3)) = q11EdgeS001G022082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 2 3 q11EdgeS001G022082F04LogH3 q11EdgeS001G022082F04LogH2 q11EdgeS001G022082F04LogH3_exact hBridge32
theorem q11EdgeS001G022082F04LogH1_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 1 5 = q11EdgeS001G022082F04LogH1 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH1 = N3.frac (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803) (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F04LogH2 = N3.frac (35015056102754833253725034018899419125602189726208946229643508888356111640928) (172382065062697450707007478700885266479147604782264585374460506778760364196665) := rfl
  have hInt19 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172382065062697450707007478700885266479147604782264585374460506778760364196665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79099371280112646189841 : Int) * (35015056102754833253725034018899419125602189726208946229643508888356111640928 : Int) * (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) = (2769668923065778699007931095441335100294847685883110195163471884372277127426885049174156565513412448 : Int) * 3677869201208356699468561 * 172382065062697450707007478700885266479147604782264585374460506778760364196665 := rfl
  have hBridge23 : ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH2) = N3.frac (2769668923065778699007931095441335100294847685883110195163471884372277127426885049174156565513412448) (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 + (2769668923065778699007931095441335100294847685883110195163471884372277127426885049174156565513412448 : Int) * 3) * (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) = (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803 : Int) * 3 * 633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH2)) = N3.frac (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803) (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803 : Int) * 633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 = (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803 : Int) * 633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH2)) = q11EdgeS001G022082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 1 4 q11EdgeS001G022082F04LogH2 q11EdgeS001G022082F04LogH1 q11EdgeS001G022082F04LogH2_exact hBridge32
theorem q11EdgeS001G022082F04LogH0_exact : hsum (q11EdgeS001G022082F04LogY ^ 2) 0 6 = q11EdgeS001G022082F04LogH0 := by
  have hBridge1 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt2 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge6 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge8 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F04LogH0 = N3.frac (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788) (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F04LogH1 = N3.frac (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803) (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065) := rfl
  have hInt19 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79099371280112646189841 : Int) * (214102564901329127385860218576614430983458207049385536260059636374393414102223395958335036971242928803 : Int) * (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) = (16935378273154647050743893395690308484007367321758082654018334380099888013803567619886973683262185429164047362455671584890323 : Int) * 3677869201208356699468561 * 633998687934790046060556862443519287649490078090507278194688493470063410924389532727482641217188549065 := rfl
  have hBridge23 : ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH1) = N3.frac (16935378273154647050743893395690308484007367321758082654018334380099888013803567619886973683262185429164047362455671584890323) (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 + (16935378273154647050743893395690308484007367321758082654018334380099888013803567619886973683262185429164047362455671584890323 : Int) * 1) * (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) = (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788 : Int) * 1 * 2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH1)) = N3.frac (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788) (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788 : Int) * 2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 = (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788 : Int) * 2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F04LogY ^ 2) * q11EdgeS001G022082F04LogH1)) = q11EdgeS001G022082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 0 5 q11EdgeS001G022082F04LogH1 q11EdgeS001G022082F04LogH0 q11EdgeS001G022082F04LogH1_exact hBridge32
theorem q11EdgeS001G022082F04LogP0_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F04LogP0 := by
  have hBridge1 : q11EdgeS001G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082F04LogP1_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F04LogP1 := by
  have hBridge1 : q11EdgeS001G022082F04LogP1 = N3.frac (79099371280112646189841) (3677869201208356699468561) := rfl
  have hBridge2 : q11EdgeS001G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt4 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge8 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge10 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79099371280112646189841 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1 * 3677869201208356699468561 := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogP0 * (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79099371280112646189841 : Int) * 3677869201208356699468561 = (79099371280112646189841 : Int) * 3677869201208356699468561 := rfl
  have hBridge19 : (q11EdgeS001G022082F04LogP0 * (q11EdgeS001G022082F04LogY ^ 2)) = q11EdgeS001G022082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 0 q11EdgeS001G022082F04LogP0 q11EdgeS001G022082F04LogP1 q11EdgeS001G022082F04LogP0_exact hBridge19
theorem q11EdgeS001G022082F04LogP2_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F04LogP2 := by
  have hBridge1 : q11EdgeS001G022082F04LogP2 = N3.frac (6256710536909109323987033935497045694611605281) (13526721861196995776638279653592954247699827410721) := rfl
  have hBridge2 : q11EdgeS001G022082F04LogP1 = N3.frac (79099371280112646189841) (3677869201208356699468561) := rfl
  have hBridge3 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt4 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge8 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge10 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge9.trans hBridge8
  have hInt11 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13526721861196995776638279653592954247699827410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79099371280112646189841 : Int) * (79099371280112646189841 : Int) * (13526721861196995776638279653592954247699827410721 : Int) = (6256710536909109323987033935497045694611605281 : Int) * 3677869201208356699468561 * 3677869201208356699468561 := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogP1 * (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (6256710536909109323987033935497045694611605281) (13526721861196995776638279653592954247699827410721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13526721861196995776638279653592954247699827410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13526721861196995776638279653592954247699827410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6256710536909109323987033935497045694611605281 : Int) * 13526721861196995776638279653592954247699827410721 = (6256710536909109323987033935497045694611605281 : Int) * 13526721861196995776638279653592954247699827410721 := rfl
  have hBridge19 : (q11EdgeS001G022082F04LogP1 * (q11EdgeS001G022082F04LogY ^ 2)) = q11EdgeS001G022082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 1 q11EdgeS001G022082F04LogP1 q11EdgeS001G022082F04LogP2 q11EdgeS001G022082F04LogP1_exact hBridge19
theorem q11EdgeS001G022082F04LogP3_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F04LogP3 := by
  have hBridge1 : q11EdgeS001G022082F04LogP3 = N3.frac (494901869751166576635081055736112455340929371076637600279245284150321) (49749513726608210882253240606316094221976220716382275721345023601373842481) := rfl
  have hBridge2 : q11EdgeS001G022082F04LogP2 = N3.frac (6256710536909109323987033935497045694611605281) (13526721861196995776638279653592954247699827410721) := rfl
  have hBridge3 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt4 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge8 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge10 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge9.trans hBridge8
  have hInt11 : (13526721861196995776638279653592954247699827410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49749513726608210882253240606316094221976220716382275721345023601373842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6256710536909109323987033935497045694611605281 : Int) * (79099371280112646189841 : Int) * (49749513726608210882253240606316094221976220716382275721345023601373842481 : Int) = (494901869751166576635081055736112455340929371076637600279245284150321 : Int) * 13526721861196995776638279653592954247699827410721 * 3677869201208356699468561 := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogP2 * (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (494901869751166576635081055736112455340929371076637600279245284150321) (49749513726608210882253240606316094221976220716382275721345023601373842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49749513726608210882253240606316094221976220716382275721345023601373842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49749513726608210882253240606316094221976220716382275721345023601373842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494901869751166576635081055736112455340929371076637600279245284150321 : Int) * 49749513726608210882253240606316094221976220716382275721345023601373842481 = (494901869751166576635081055736112455340929371076637600279245284150321 : Int) * 49749513726608210882253240606316094221976220716382275721345023601373842481 := rfl
  have hBridge19 : (q11EdgeS001G022082F04LogP2 * (q11EdgeS001G022082F04LogY ^ 2)) = q11EdgeS001G022082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 2 q11EdgeS001G022082F04LogP2 q11EdgeS001G022082F04LogP3 q11EdgeS001G022082F04LogP2_exact hBridge19
theorem q11EdgeS001G022082F04LogP4_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F04LogP4 := by
  have hBridge1 : q11EdgeS001G022082F04LogP4 = N3.frac (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961) (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841) := rfl
  have hBridge2 : q11EdgeS001G022082F04LogP3 = N3.frac (494901869751166576635081055736112455340929371076637600279245284150321) (49749513726608210882253240606316094221976220716382275721345023601373842481) := rfl
  have hBridge3 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt4 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge8 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge10 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge9.trans hBridge8
  have hInt11 : (49749513726608210882253240606316094221976220716382275721345023601373842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494901869751166576635081055736112455340929371076637600279245284150321 : Int) * (79099371280112646189841 : Int) * (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 : Int) = (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961 : Int) * 49749513726608210882253240606316094221976220716382275721345023601373842481 * 3677869201208356699468561 := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogP3 * (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961) (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961 : Int) * 182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 = (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961 : Int) * 182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 := rfl
  have hBridge19 : (q11EdgeS001G022082F04LogP3 * (q11EdgeS001G022082F04LogY ^ 2)) = q11EdgeS001G022082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 3 q11EdgeS001G022082F04LogP3 q11EdgeS001G022082F04LogP4 q11EdgeS001G022082F04LogP3_exact hBridge19
theorem q11EdgeS001G022082F04LogP5_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F04LogP5 := by
  have hBridge1 : q11EdgeS001G022082F04LogP5 = N3.frac (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201) (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801) := rfl
  have hBridge2 : q11EdgeS001G022082F04LogP4 = N3.frac (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961) (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841) := rfl
  have hBridge3 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt4 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge8 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge10 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge9.trans hBridge8
  have hInt11 : (182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39146426742669475068357505266187982224429464128691509842807926062876354649071481047747088961 : Int) * (79099371280112646189841 : Int) * (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 : Int) = (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201 : Int) * 182972204310184717477794188295387961803604640141560542047529146744607044999823818968970459225739841 * 3677869201208356699468561 := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogP4 * (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201) (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201 : Int) * 672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 = (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201 : Int) * 672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 := rfl
  have hBridge19 : (q11EdgeS001G022082F04LogP4 * (q11EdgeS001G022082F04LogY ^ 2)) = q11EdgeS001G022082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 4 q11EdgeS001G022082F04LogP4 q11EdgeS001G022082F04LogP5 q11EdgeS001G022082F04LogP4_exact hBridge19
theorem q11EdgeS001G022082F04LogP6_exact : (q11EdgeS001G022082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F04LogP6 := by
  have hBridge1 : q11EdgeS001G022082F04LogP6 = N3.frac (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041) (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361) := rfl
  have hBridge2 : q11EdgeS001G022082F04LogP5 = N3.frac (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201) (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801) := rfl
  have hBridge3 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hInt4 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge8 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge10 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge9.trans hBridge8
  have hInt11 : (672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3096457743208143522573165233768424452234458637970857252524193064846923262827637448203539746253811992248455921445201 : Int) * (79099371280112646189841 : Int) * (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 : Int) = (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041 : Int) * 672947834909631307617022945386107339344366112064946225565110168000843286916798298688283594779285584405246057448816744638801 * 3677869201208356699468561 := rfl
  have hBridge15 : (q11EdgeS001G022082F04LogP5 * (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041) (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041 : Int) * 2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 = (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041 : Int) * 2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 := rfl
  have hBridge19 : (q11EdgeS001G022082F04LogP5 * (q11EdgeS001G022082F04LogY ^ 2)) = q11EdgeS001G022082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04LogY ^ 2) 5 q11EdgeS001G022082F04LogP5 q11EdgeS001G022082F04LogP6 q11EdgeS001G022082F04LogP5_exact hBridge19
def q11EdgeS001G022082F04LogPositive : QI := ⟨((265494164981 : Rat) / 68719476736), ((4247906639763 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082F04LogPositive_exact : logPos q11EdgeS001G022082F04LogArgument q11EdgeS001G022082F04LogK = q11EdgeS001G022082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082F04LogArgument q11EdgeS001G022082F04LogK q11EdgeS001G022082F04LogDown q11EdgeS001G022082F04LogUp q11EdgeS001G022082F04LogY q11EdgeS001G022082F04LogH0 q11EdgeS001G022082F04LogP6 q11EdgeS001G022082F04LogPositive
    q11EdgeS001G022082F04LogDown_exact q11EdgeS001G022082F04LogUp_exact q11EdgeS001G022082F04LogY_exact q11EdgeS001G022082F04LogH0_exact q11EdgeS001G022082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04LogDown = N3.frac (818265523305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082F04LogUp = N3.frac (409132761653) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082F04LogY = N3.frac (-281246104471) (1917777151081) := rfl
  have hBridge7 : q11EdgeS001G022082F04LogH0 = N3.frac (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788) (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465) := rfl
  have hBridge8 : q11EdgeS001G022082F04LogP6 = N3.frac (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041) (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818265523305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818265523304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917777151081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917777151080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281246104471 : Int) * 1 < (0 : Int) * 1917777151081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281246104470 rfl
  have hBridge16 : q11EdgeS001G022082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082F04LogY) = N3.frac (281246104471) (1917777151081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281246104471) (1917777151081))
  have hInt18 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281246104471 : Int) * (2348699626235027127943728399158552239312235945626796754237125066503021877180509672574789629593486735393341636422605691758335788 : Int) * (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) = (-660562620451095092025180920758995771590720103952355555519258188360401713506708154297995287725497163643588495155106259090304130716946108148 : Int) * 1917777151081 * 2331764247961872480892984505762861930828228578305038671583106732122921989166706104954902655910224549964177589060150020173445465 := rfl
  have hBridge22 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0) = N3.frac (-660562620451095092025180920758995771590720103952355555519258188360401713506708154297995287725497163643588495155106259090304130716946108148) (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-660562620451095092025180920758995771590720103952355555519258188360401713506708154297995287725497163643588495155106259090304130716946108148 : Int) * (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) = (-1321125240902190184050361841517991543181440207904711111038516376720803427013416308595990575450994327287176990310212518180608261433892216296 : Int) * 1 * 4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) = N3.frac (-1321125240902190184050361841517991543181440207904711111038516376720803427013416308595990575450994327287176990310212518180608261433892216296) (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4746525520332903414814595700000100356609115711426814429475269688117298980059521204895942822922174169300635230275266737700132408829606802152805438577918655575241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281246104471 : Int) * (244927860683200646978317916754257550527659408499337812901666591895821251460500399302152800585619120632841792811357210059393516694924403041 : Int) * (4746525520332903414814595700000100356609115711426814429475269688117298980059521204895942822922174169300635230275266737700132408829606802152805438577918655575241 : Int) = (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * 1917777151081 * 2475014116033978794346290247181097448890946150430305023114969306068756299551903434181774045316827571083086804916019518527434383761142546362600235361 := rfl
  have hBridge32 : ((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) = N3.frac (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311) (4746525520332903414814595700000100356609115711426814429475269688117298980059521204895942822922174169300635230275266737700132408829606802152805438577918655575241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917777151081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281246104471 : Int) * (-281246104471 : Int) * (3677869201208356699468561 : Int) = (79099371280112646189841 : Int) * 1917777151081 * 1917777151081 := rfl
  have hBridge37 : (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) = N3.frac (79099371280112646189841) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082F04LogY ^ 2) = (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogY) := pow_two q11EdgeS001G022082F04LogY
  have hBridge39 : (q11EdgeS001G022082F04LogY ^ 2) = N3.frac (79099371280112646189841) (3677869201208356699468561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3677869201208356699468561 - (79099371280112646189841 : Int) * 1) * (3677869201208356699468561 : Int) = (3598769829928244053278720 : Int) * 1 * 3677869201208356699468561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2)) = N3.frac (3598769829928244053278720) (3677869201208356699468561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4746525520332903414814595700000100356609115711426814429475269688117298980059521204895942822922174169300635230275266737700132408829606802152805438577918655575241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3677869201208356699468561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4644442720786908206585945632167910168249761117549603199212816055464361447889065558237358574716310700266230377354846031140475860902378661180969301285659811512320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3598769829928244053278720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * 3677869201208356699468561 * (4644442720786908206585945632167910168249761117549603199212816055464361447889065558237358574716310700266230377354846031140475860902378661180969301285659811512320 : Int) = (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * 4746525520332903414814595700000100356609115711426814429475269688117298980059521204895942822922174169300635230275266737700132408829606802152805438577918655575241 * (3598769829928244053278720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))) = N3.frac (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311) (4644442720786908206585945632167910168249761117549603199212816055464361447889065558237358574716310700266230377354846031140475860902378661180969301285659811512320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4644442720786908206585945632167910168249761117549603199212816055464361447889065558237358574716310700266230377354846031140475860902378661180969301285659811512320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * (2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 : Int) = (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * 1 * 4644442720786908206585945632167910168249761117549603199212816055464361447889065558237358574716310700266230377354846031140475860902378661180969301285659811512320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2)))) = N3.frac (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311) (2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G022082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G022082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409132761653 : Int) * 1099511627776 - (818265523305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G022082F04LogUp - q11EdgeS001G022082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818265523305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818265523305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818265523305 : Int) = (1 : Int) * 1099511627776 * (818265523305 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082F04LogUp - q11EdgeS001G022082F04LogDown) / q11EdgeS001G022082F04LogDown) = N3.frac (1) (818265523305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (107286626850177579572135344103078724886569481815395833901816050881226749446237414395282983075946777176149921716896943319344992386844947073280390859698741645934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1321125240902190184050361841517991543181440207904711111038516376720803427013416308595990575450994327287176990310212518180608261433892216296 : Int) * 2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 - (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * 4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665) * (107286626850177579572135344103078724886569481815395833901816050881226749446237414395282983075946777176149921716896943319344992386844947073280390859698741645934592 : Int) = (-31696171059952390128471239275554740199235729066088249715650442165321832765214197129868671137375035456847333463009948197131353622826323705407611027279351674409709 : Int) * 4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 * 2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) = N3.frac (-31696171059952390128471239275554740199235729066088249715650442165321832765214197129868671137375035456847333463009948197131353622826323705407611027279351674409709) (107286626850177579572135344103078724886569481815395833901816050881226749446237414395282983075946777176149921716896943319344992386844947073280390859698741645934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (107286626850177579572135344103078724886569481815395833901816050881226749446237414395282983075946777176149921716896943319344992386844947073280390859698741645934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-31696171059952390128471239275554740199235729066088249715650442165321832765214197129868671137375035456847333463009948197131353622826323705407611027279351674409709 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 107286626850177579572135344103078724886569481815395833901816050881226749446237414395282983075946777176149921716896943319344992386844947073280390859698741645934592) * (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 : Int) = (197647269448267317465309864117722476477953961274075015896725541900607083894527016483729082798556828758233790800789178871488901482517622987786362700945978666761054808394286091567 : Int) * 107286626850177579572135344103078724886569481815395833901816050881226749446237414395282983075946777176149921716896943319344992386844947073280390859698741645934592 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogK : Rat) * L2.lo)) = N3.frac (197647269448267317465309864117722476477953961274075015896725541900607083894527016483729082798556828758233790800789178871488901482517622987786362700945978666761054808394286091567) (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1321125240902190184050361841517991543181440207904711111038516376720803427013416308595990575450994327287176990310212518180608261433892216296 : Int) * 2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 + (68885006693565982594718791287319000289742659177910827861662773954342665636601856632070482048708265181719374494637906695663281111280791293116396096311 : Int) * 4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665) * (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 : Int) = (-158480855267937077549928712419013619421437267196580140038057408354520962259164674125233297922858614577733448801095389969134055220735182653626329558976983375552863 : Int) * 4471804196448850267117161432301376180276911089675703987376183220857849159481335179137223393435190864329285837352921658034694921355619297665 * 2322221360393454103292972816083955084124880558774801599606408027732180723944532779118679287358155350133115188677423015570237930451189330590484650642829905756160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) = N3.frac (-158480855267937077549928712419013619421437267196580140038057408354520962259164674125233297922858614577733448801095389969134055220735182653626329558976983375552863) (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818265523305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-158480855267937077549928712419013619421437267196580140038057408354520962259164674125233297922858614577733448801095389969134055220735182653626329558976983375552863 : Int) * 818265523305 + (1 : Int) * 536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960) * (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 : Int) = (-158480855267281504121777642680890728411659366696609316072905600461305132796708749825973618420631545104588265710482064976401322677373165021351225921838289772093791 : Int) * 536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 * 818265523305 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogUp - q11EdgeS001G022082F04LogDown) / q11EdgeS001G022082F04LogDown)) = N3.frac (-158480855267281504121777642680890728411659366696609316072905600461305132796708749825973618420631545104588265710482064976401322677373165021351225921838289772093791) (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-158480855267281504121777642680890728411659366696609316072905600461305132796708749825973618420631545104588265710482064976401322677373165021351225921838289772093791 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960) * (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 : Int) = (197647269451364894228825064971298020832553278725258744520301104837367595869473679133818970393698311551231808216488763768009510679015097830360213235972892978375393275590842397393 : Int) * 536433134250887897860676720515393624432847409076979169509080254406133747231187071976414915379733885880749608584484716596724961934224735366401954298493708229672960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogUp - q11EdgeS001G022082F04LogDown) / q11EdgeS001G022082F04LogDown)) + ((q11EdgeS001G022082F04LogK : Rat) * L2.hi)) = N3.frac (197647269451364894228825064971298020832553278725258744520301104837367595869473679133818970393698311551231808216488763768009510679015097830360213235972892978375393275590842397393) (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247906639696 : Int) * 51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 ≤ (197647269448267317465309864117722476477953961274075015896725541900607083894527016483729082798556828758233790800789178871488901482517622987786362700945978666761054808394286091567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2868828692126184447859704828442194948929127578413478802033096198382130982161823776110689097635509665165691291100699753350510686517515653802851020333443204353289356269156564992 rfl
  have hInt115 : (197647269448267317465309864117722476477953961274075015896725541900607083894527016483729082798556828758233790800789178871488901482517622987786362700945978666761054808394286091567 : Int) * 1099511627776 < ((4247906639696 : Int)+1) * 51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48289421568311580469578489495611915047184402492556977274501199303911813112609282178671311957102905660070591876212372126677733516499217073858468168594560891646710643730843435007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogK : Rat) * L2.lo))) = N3.frac (4247906639696) 1099511627776 := root129_rdn_cert (4247906639696 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247906639763 : Int)-1) * 51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 < (197647269451364894228825064971298020832553278725258744520301104837367595869473679133818970393698311551231808216488763768009510679015097830360213235972892978375393275590842397393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32245980916945998131370282551653818215021019846974551683855062899727401906343053211380434236445082076218449629317492043580395319396902887726843284636963277051692516651688787967 rfl
  have hInt119 : (197647269451364894228825064971298020832553278725258744520301104837367595869473679133818970393698311551231808216488763768009510679015097830360213235972892978375393275590842397393 : Int) * 1099511627776 ≤ (4247906639763 : Int) * 51158250260437764917438194324054109996113530070970456076534295502293944094771105954782001054738415325236283167313071880028244203016732727661319188928004096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18912269343491766786067911772400291781092510223995904392679232602566542188428052743401566818293333249017833537995579836447848883619829839934475904291040818948307483348311212032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogUp - q11EdgeS001G022082F04LogDown) / q11EdgeS001G022082F04LogDown)) + ((q11EdgeS001G022082F04LogK : Rat) * L2.hi))) = N3.frac (4247906639763) 1099511627776 := root129_rup_cert (4247906639763 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082F04LogPositive.lo = N3.frac (265494164981) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G022082F04LogPositive.hi = N3.frac (4247906639763) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247906639696 : Int) * 68719476736 = (265494164981 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogK : Rat) * L2.lo))) = q11EdgeS001G022082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247906639763 : Int) * 1099511627776 = (4247906639763 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082F04LogY * q11EdgeS001G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082F04LogY) * q11EdgeS001G022082F04LogP6) / ((1 : Rat) - (q11EdgeS001G022082F04LogY ^ 2))))) + ((q11EdgeS001G022082F04LogUp - q11EdgeS001G022082F04LogDown) / q11EdgeS001G022082F04LogDown)) + ((q11EdgeS001G022082F04LogK : Rat) * L2.hi))) = q11EdgeS001G022082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082F04LogValue : QI := ⟨((265494164981 : Rat) / 68719476736), ((4247906639763 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082F04LogValue_exact : logI q11EdgeS001G022082F04LogArgument = q11EdgeS001G022082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082F04LogArgument q11EdgeS001G022082F04LogK q11EdgeS001G022082F04LogPositive q11EdgeS001G022082F04LogValue q11EdgeS001G022082F04LogK_exact q11EdgeS001G022082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04LogArgument = N3.frac (4672735296266412008698886912199568216326761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (4672735296266412008698886912199568216326761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4672735296266412008698886912199568216326760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F04LogPositive.lo = N3.frac (265494164981) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G022082F04LogPositive.hi = N3.frac (4247906639763) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082F04LogValue.lo = N3.frac (265494164981) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G022082F04LogValue.hi = N3.frac (4247906639763) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265494164981 : Int) * 68719476736 = (265494164981 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G022082F04LogPositive.lo = q11EdgeS001G022082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247906639763 : Int) * 1099511627776 = (4247906639763 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082F04LogPositive.hi = q11EdgeS001G022082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082F04AtanMagnitude : Rat := ((2161378418687745987181 : Rat) / 34331144712500000000)
def q11EdgeS001G022082F04AtanReduced : Rat := ((34331144712500000000 : Rat) / 2161378418687745987181)
def q11EdgeS001G022082F04AtanRatio : Rat := ((34331144712500000000 : Rat) / 2161378418687745987181)
def q11EdgeS001G022082F04AtanDown : Rat := ((17464545995 : Rat) / 1099511627776)
def q11EdgeS001G022082F04AtanUp : Rat := ((4366136499 : Rat) / 274877906944)
def q11EdgeS001G022082F04AtanIndex : Nat := 0
theorem q11EdgeS001G022082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082F04AtanArgument = q11EdgeS001G022082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082F04AtanArgument = N3.frac (2161378418687745987181) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (2161378418687745987181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161378418687745987181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082F04AtanMagnitude = N3.frac (2161378418687745987181) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161378418687745987181 : Int) * 34331144712500000000 = (2161378418687745987181 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082F04AtanArgument = q11EdgeS001G022082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082F04AtanMagnitude = q11EdgeS001G022082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G022082F04AtanMagnitude = N3.frac (2161378418687745987181) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (2161378418687745987181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2127047273975245987180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (2161378418687745987181 : Int) = (34331144712500000000 : Int) * 1 * (2161378418687745987181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082F04AtanMagnitude) = N3.frac (34331144712500000000) (2161378418687745987181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082F04AtanReduced = N3.frac (34331144712500000000) (2161378418687745987181) := rfl
  have hInt14 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 2161378418687745987181 = (34331144712500000000 : Int) * 2161378418687745987181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082F04AtanMagnitude) = q11EdgeS001G022082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082F04AtanIndex_exact : atIdx q11EdgeS001G022082F04AtanReduced = q11EdgeS001G022082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G022082F04AtanReduced = N3.frac (34331144712500000000) (2161378418687745987181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2161378418687745987181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161378418687745987180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 2161378418687745987181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1886729260987745987180 rfl
  have hBridge13 : q11EdgeS001G022082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082F04AtanIndex]
theorem q11EdgeS001G022082F04AtanRatio_exact : (q11EdgeS001G022082F04AtanReduced - (q11EdgeS001G022082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082F04AtanReduced * ((q11EdgeS001G022082F04AtanIndex : Rat) / 4)) = q11EdgeS001G022082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G022082F04AtanReduced = N3.frac (34331144712500000000) (2161378418687745987181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 2161378418687745987181) * (2161378418687745987181 : Int) = (34331144712500000000 : Int) * 2161378418687745987181 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082F04AtanReduced - ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (2161378418687745987181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2161378418687745987181 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082F04AtanReduced * ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082F04AtanReduced * ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (2161378418687745987181 : Int) = (34331144712500000000 : Int) * 2161378418687745987181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F04AtanReduced - ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F04AtanReduced * ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (2161378418687745987181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082F04AtanRatio = N3.frac (34331144712500000000) (2161378418687745987181) := rfl
  have hInt35 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2161378418687745987181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 2161378418687745987181 = (34331144712500000000 : Int) * 2161378418687745987181 := rfl
  have hBridge38 : ((q11EdgeS001G022082F04AtanReduced - ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F04AtanReduced * ((q11EdgeS001G022082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082F04AtanDown_exact : rdn q11EdgeS001G022082F04AtanRatio = q11EdgeS001G022082F04AtanDown := by
  have hBridge1 : q11EdgeS001G022082F04AtanRatio = N3.frac (34331144712500000000) (2161378418687745987181) := rfl
  have hInt2 : 0 < (2161378418687745987181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17464545995 : Int) * 2161378418687745987181 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481783198400745109905 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((17464545995 : Int)+1) * 2161378418687745987181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1679595220287000877275 rfl
  have hBridge5 : (rdn q11EdgeS001G022082F04AtanRatio) = N3.frac (17464545995) 1099511627776 := root129_rdn_cert (17464545995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17464545995 : Int) * 1099511627776 = (17464545995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082F04AtanRatio) = q11EdgeS001G022082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082F04AtanUp_exact : rup q11EdgeS001G022082F04AtanRatio = q11EdgeS001G022082F04AtanUp := by
  have hBridge1 : q11EdgeS001G022082F04AtanRatio = N3.frac (34331144712500000000) (2161378418687745987181) := rfl
  have hInt2 : 0 < (2161378418687745987181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17464545996 : Int)-1) * 2161378418687745987181 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481783198400745109904 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (17464545996 : Int) * 2161378418687745987181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1679595220287000877276 rfl
  have hBridge5 : (rup q11EdgeS001G022082F04AtanRatio) = N3.frac (17464545996) 1099511627776 := root129_rup_cert (17464545996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F04AtanUp = N3.frac (4366136499) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17464545996 : Int) * 274877906944 = (4366136499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082F04AtanRatio) = q11EdgeS001G022082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082F04AtanH0 : Rat := ((1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G022082F04AtanH1 : Rat := ((493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G022082F04AtanH2 : Rat := ((1224204401473153848091134122815213037701555469736035635775599261108182554893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G022082F04AtanH3 : Rat := ((144660275368840776527872527908070143072614775325199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G022082F04AtanH4 : Rat := ((13295438922459617686907711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G022082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F04AtanP1 : Rat := ((305010366811470540025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G022082F04AtanP2 : Rat := ((93031323862467809480970235628465127000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G022082F04AtanP3 : Rat := ((28375518216248018846926423792846120471079205347827377262515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G022082F04AtanP4 : Rat := ((8654827219603372465703931079178866313186810948522835801809318649661710408750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G022082F04AtanP5 : Rat := ((2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G022082F04AtanP6 : Rat := ((805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G022082F04AtanH6_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 6 0 = q11EdgeS001G022082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082F04AtanH5_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 5 1 = q11EdgeS001G022082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-305010366811470540025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH6)) = q11EdgeS001G022082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F04AtanDown ^ 2) 5 0 q11EdgeS001G022082F04AtanH6 q11EdgeS001G022082F04AtanH5 q11EdgeS001G022082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_884d977b0b7e4c7a : q11EdgeS001G022082F04AtanH4 = N3.frac (13295438922459617686907711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanH4_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 4 2 = q11EdgeS001G022082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH4 = N3.frac (13295438922459617686907711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_884d977b0b7e4c7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-305010366811470540025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-305010366811470540025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH5) = N3.frac (-305010366811470540025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-305010366811470540025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295438922459617686907711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH5)) = N3.frac (13295438922459617686907711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295438922459617686907711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295438922459617686907711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH5)) = q11EdgeS001G022082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F04AtanDown ^ 2) 4 1 q11EdgeS001G022082F04AtanH5 q11EdgeS001G022082F04AtanH4 q11EdgeS001G022082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d3f0f4af3825690 : q11EdgeS001G022082F04AtanH3 = N3.frac (144660275368840776527872527908070143072614775325199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanH3_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 3 3 = q11EdgeS001G022082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH3 = N3.frac (144660275368840776527872527908070143072614775325199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d3f0f4af3825690
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F04AtanH4 = N3.frac (13295438922459617686907711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_884d977b0b7e4c7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-305010366811470540025 : Int) * (13295438922459617686907711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4055246702658910613181504405982267617506632775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH4) = N3.frac (-4055246702658910613181504405982267617506632775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4055246702658910613181504405982267617506632775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144660275368840776527872527908070143072614775325199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH4)) = N3.frac (144660275368840776527872527908070143072614775325199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144660275368840776527872527908070143072614775325199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144660275368840776527872527908070143072614775325199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH4)) = q11EdgeS001G022082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F04AtanDown ^ 2) 3 2 q11EdgeS001G022082F04AtanH4 q11EdgeS001G022082F04AtanH3 q11EdgeS001G022082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80ba3d465ac30fa8 : q11EdgeS001G022082F04AtanH2 = N3.frac (1224204401473153848091134122815213037701555469736035635775599261108182554893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanH2_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 2 4 = q11EdgeS001G022082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH2 = N3.frac (1224204401473153848091134122815213037701555469736035635775599261108182554893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80ba3d465ac30fa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F04AtanH3 = N3.frac (144660275368840776527872527908070143072614775325199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d3f0f4af3825690
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305010366811470540025 : Int) * (144660275368840776527872527908070143072614775325199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-44122883653298462018209039925898753378174159753660440534767277520589975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH3) = N3.frac (-44122883653298462018209039925898753378174159753660440534767277520589975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-44122883653298462018209039925898753378174159753660440534767277520589975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224204401473153848091134122815213037701555469736035635775599261108182554893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH3)) = N3.frac (1224204401473153848091134122815213037701555469736035635775599261108182554893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224204401473153848091134122815213037701555469736035635775599261108182554893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224204401473153848091134122815213037701555469736035635775599261108182554893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH3)) = q11EdgeS001G022082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F04AtanDown ^ 2) 2 3 q11EdgeS001G022082F04AtanH3 q11EdgeS001G022082F04AtanH2 q11EdgeS001G022082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f6b588ae59b99c8e : q11EdgeS001G022082F04AtanH1 = N3.frac (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanH1_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 1 5 = q11EdgeS001G022082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH1 = N3.frac (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6b588ae59b99c8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F04AtanH2 = N3.frac (1224204401473153848091134122815213037701555469736035635775599261108182554893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80ba3d465ac30fa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305010366811470540025 : Int) * (1224204401473153848091134122815213037701555469736035635775599261108182554893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-74679006709108680228997455761075300210577765916518410893230321213081213758435379720661383218465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH2) = N3.frac (-74679006709108680228997455761075300210577765916518410893230321213081213758435379720661383218465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-74679006709108680228997455761075300210577765916518410893230321213081213758435379720661383218465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH2)) = N3.frac (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH2)) = q11EdgeS001G022082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F04AtanDown ^ 2) 1 4 q11EdgeS001G022082F04AtanH2 q11EdgeS001G022082F04AtanH1 q11EdgeS001G022082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2868dab414da122a : q11EdgeS001G022082F04AtanH0 = N3.frac (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanH0_exact : hsum (-q11EdgeS001G022082F04AtanDown ^ 2) 0 6 = q11EdgeS001G022082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge8 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (-305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F04AtanH0 = N3.frac (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2868dab414da122a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F04AtanH1 = N3.frac (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6b588ae59b99c8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305010366811470540025 : Int) * (493338326291021120353021016669405463173014166898470271446873381085719675441569531675583580699130591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-150473303864181292483009553341573944361697550465578558354207350038015516227260900317156499415004508779652973726767404775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH1) = N3.frac (-150473303864181292483009553341573944361697550465578558354207350038015516227260900317156499415004508779652973726767404775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-150473303864181292483009553341573944361697550465578558354207350038015516227260900317156499415004508779652973726767404775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH1)) = N3.frac (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F04AtanDown ^ 2)) * q11EdgeS001G022082F04AtanH1)) = q11EdgeS001G022082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F04AtanDown ^ 2) 0 5 q11EdgeS001G022082F04AtanH1 q11EdgeS001G022082F04AtanH0 q11EdgeS001G022082F04AtanH1_exact hBridge33
theorem q11EdgeS001G022082F04AtanP0_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b48e13423063749 : q11EdgeS001G022082F04AtanP1 = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanP1_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP1 = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b48e13423063749
  have hBridge2 : q11EdgeS001G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge10 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (305010366811470540025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04AtanP0 * (q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305010366811470540025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (305010366811470540025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F04AtanP0 * (q11EdgeS001G022082F04AtanDown ^ 2)) = q11EdgeS001G022082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04AtanDown ^ 2) 0 q11EdgeS001G022082F04AtanP0 q11EdgeS001G022082F04AtanP1 q11EdgeS001G022082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b2bc63c8d25db62 : q11EdgeS001G022082F04AtanP2 = N3.frac (93031323862467809480970235628465127000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanP2_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP2 = N3.frac (93031323862467809480970235628465127000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b2bc63c8d25db62
  have hBridge2 : q11EdgeS001G022082F04AtanP1 = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b48e13423063749
  have hBridge3 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge10 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305010366811470540025 : Int) * (305010366811470540025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93031323862467809480970235628465127000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04AtanP1 * (q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (93031323862467809480970235628465127000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93031323862467809480970235628465127000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93031323862467809480970235628465127000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F04AtanP1 * (q11EdgeS001G022082F04AtanDown ^ 2)) = q11EdgeS001G022082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04AtanDown ^ 2) 1 q11EdgeS001G022082F04AtanP1 q11EdgeS001G022082F04AtanP2 q11EdgeS001G022082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e1991285ba16e4f3 : q11EdgeS001G022082F04AtanP3 = N3.frac (28375518216248018846926423792846120471079205347827377262515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanP3_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP3 = N3.frac (28375518216248018846926423792846120471079205347827377262515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1991285ba16e4f3
  have hBridge2 : q11EdgeS001G022082F04AtanP2 = N3.frac (93031323862467809480970235628465127000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b2bc63c8d25db62
  have hBridge3 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge10 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93031323862467809480970235628465127000625 : Int) * (305010366811470540025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28375518216248018846926423792846120471079205347827377262515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04AtanP2 * (q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (28375518216248018846926423792846120471079205347827377262515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28375518216248018846926423792846120471079205347827377262515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28375518216248018846926423792846120471079205347827377262515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F04AtanP2 * (q11EdgeS001G022082F04AtanDown ^ 2)) = q11EdgeS001G022082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04AtanDown ^ 2) 2 q11EdgeS001G022082F04AtanP2 q11EdgeS001G022082F04AtanP3 q11EdgeS001G022082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_391b326024a7e045 : q11EdgeS001G022082F04AtanP4 = N3.frac (8654827219603372465703931079178866313186810948522835801809318649661710408750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanP4_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP4 = N3.frac (8654827219603372465703931079178866313186810948522835801809318649661710408750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_391b326024a7e045
  have hBridge2 : q11EdgeS001G022082F04AtanP3 = N3.frac (28375518216248018846926423792846120471079205347827377262515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1991285ba16e4f3
  have hBridge3 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge10 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28375518216248018846926423792846120471079205347827377262515625 : Int) * (305010366811470540025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8654827219603372465703931079178866313186810948522835801809318649661710408750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04AtanP3 * (q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (8654827219603372465703931079178866313186810948522835801809318649661710408750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8654827219603372465703931079178866313186810948522835801809318649661710408750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8654827219603372465703931079178866313186810948522835801809318649661710408750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F04AtanP3 * (q11EdgeS001G022082F04AtanDown ^ 2)) = q11EdgeS001G022082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04AtanDown ^ 2) 3 q11EdgeS001G022082F04AtanP3 q11EdgeS001G022082F04AtanP4 q11EdgeS001G022082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ee0906fc78c80bb : q11EdgeS001G022082F04AtanP5 = N3.frac (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanP5_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP5 = N3.frac (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ee0906fc78c80bb
  have hBridge2 : q11EdgeS001G022082F04AtanP4 = N3.frac (8654827219603372465703931079178866313186810948522835801809318649661710408750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_391b326024a7e045
  have hBridge3 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge10 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8654827219603372465703931079178866313186810948522835801809318649661710408750390625 : Int) * (305010366811470540025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04AtanP4 * (q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F04AtanP4 * (q11EdgeS001G022082F04AtanDown ^ 2)) = q11EdgeS001G022082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04AtanDown ^ 2) 4 q11EdgeS001G022082F04AtanP4 q11EdgeS001G022082F04AtanP5 q11EdgeS001G022082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f36e83b46b5a4d3a : q11EdgeS001G022082F04AtanP6 = N3.frac (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanP6_exact : (q11EdgeS001G022082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G022082F04AtanP6 = N3.frac (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f36e83b46b5a4d3a
  have hBridge2 : q11EdgeS001G022082F04AtanP5 = N3.frac (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ee0906fc78c80bb
  have hBridge3 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17464545995 : Int) * (17464545995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305010366811470540025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F04AtanDown ^ 2) = (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanDown) := pow_two q11EdgeS001G022082F04AtanDown
  have hBridge10 : (q11EdgeS001G022082F04AtanDown ^ 2) = N3.frac (305010366811470540025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2639812024941124328313296387155105738236835514510739566373171787682555744677258176128061715898447265625 : Int) * (305010366811470540025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F04AtanP5 * (q11EdgeS001G022082F04AtanDown ^ 2)) = N3.frac (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F04AtanP5 * (q11EdgeS001G022082F04AtanDown ^ 2)) = q11EdgeS001G022082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F04AtanDown ^ 2) 5 q11EdgeS001G022082F04AtanP5 q11EdgeS001G022082F04AtanP6 q11EdgeS001G022082F04AtanP5_exact hBridge19
def q11EdgeS001G022082F04AtanSeries : QI := ⟨((37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Rat) / (693 * 2 ^ 520)), ((37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G022082F04AtanShifted : QI := ⟨((37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Rat) / (693 * 2 ^ 520)), ((37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G022082F04AtanPositive : QI := ⟨((352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389 : Rat) / (66089630126953125 * 2 ^ 520)), ((352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G022082F04AtanValue : QI := ⟨((1709645748721 : Rat) / 1099511627776), ((1709645748723 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1c02c04bb672c20e : q11EdgeS001G022082F04AtanSeries.lo = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d0e092f82fddcaf : q11EdgeS001G022082F04AtanSeries.hi = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanSeries_exact : atser q11EdgeS001G022082F04AtanRatio = q11EdgeS001G022082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082F04AtanRatio q11EdgeS001G022082F04AtanDown q11EdgeS001G022082F04AtanUp q11EdgeS001G022082F04AtanH0 q11EdgeS001G022082F04AtanP6 q11EdgeS001G022082F04AtanSeries
    q11EdgeS001G022082F04AtanDown_exact q11EdgeS001G022082F04AtanUp_exact q11EdgeS001G022082F04AtanH0_exact q11EdgeS001G022082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04AtanDown = N3.frac (17464545995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082F04AtanUp = N3.frac (4366136499) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G022082F04AtanH0 = N3.frac (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2868dab414da122a
  have hBridge7 : q11EdgeS001G022082F04AtanP6 = N3.frac (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f36e83b46b5a4d3a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17464545995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17464545995 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (17464545995 : Int) * (1789348692210363471339068976644745654966124416880186315833292726732630786541443686978027073323720512676301245203387245504793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (31250162536200991060869034383089741266232280045496568317040137578320996438906070244930136376417354418160243643330329678914814341454035 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanH0) = N3.frac (31250162536200991060869034383089741266232280045496568317040137578320996438906070244930136376417354418160243643330329678914814341454035) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17464545995 : Int) * (805170034040623149273805621239712516660952521805740192377290979128902660722271221582733278355758223476621599445703369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14061929093298178688954129120830508167802409137587590044793346698495305552061985670196482037661277467006946730729952995482908935546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) = N3.frac (14061929093298178688954129120830508167802409137587590044793346698495305552061985670196482037661277467006946730729952995482908935546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14061929093298178688954129120830508167802409137587590044793346698495305552061985670196482037661277467006946730729952995482908935546875 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1081686853330629129919548393910039089830954549045199234214872822961177350158614282322806310589329035923611286979227153498685302734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) / (13 : Rat)) = N3.frac (1081686853330629129919548393910039089830954549045199234214872822961177350158614282322806310589329035923611286979227153498685302734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((31250162536200991060869034383089741266232280045496568317040137578320996438906070244930136376417354418160243643330329678914814341454035 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1081686853330629129919548393910039089830954549045199234214872822961177350158614282322806310589329035923611286979227153498685302734375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanH0) - ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) / (13 : Rat))) = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((31250162536200991060869034383089741266232280045496568317040137578320996438906070244930136376417354418160243643330329678914814341454035 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1081686853330629129919548393910039089830954549045199234214872822961177350158614282322806310589329035923611286979227153498685302734375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (37779128357167161875932600865192872725221288912127117276379537627192410100333845884400195212014022865513826335577883923381593376368677964035635012322529542035 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanH0) + ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) / (13 : Rat))) = N3.frac (37779128357167161875932600865192872725221288912127117276379537627192410100333845884400195212014022865513826335577883923381593376368677964035635012322529542035) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4366136499 : Int) * 1099511627776 - (17464545995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G022082F04AtanUp - q11EdgeS001G022082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((37779128357167161875932600865192872725221288912127117276379537627192410100333845884400195212014022865513826335577883923381593376368677964035635012322529542035 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanH0) + ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F04AtanUp - q11EdgeS001G022082F04AtanDown)) = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082F04AtanSeries.lo = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c02c04bb672c20e
  have hBridge52 : q11EdgeS001G022082F04AtanSeries.hi = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d0e092f82fddcaf
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanH0) - ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) / (13 : Rat))) = q11EdgeS001G022082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanH0) + ((q11EdgeS001G022082F04AtanDown * q11EdgeS001G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F04AtanUp - q11EdgeS001G022082F04AtanDown)) = q11EdgeS001G022082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00bd4cba133e3782 : q11EdgeS001G022082F04AtanShifted.lo = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b79a0c38cff0aae : q11EdgeS001G022082F04AtanShifted.hi = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanShifted_exact : atanS q11EdgeS001G022082F04AtanReduced = q11EdgeS001G022082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082F04AtanReduced q11EdgeS001G022082F04AtanRatio q11EdgeS001G022082F04AtanIndex q11EdgeS001G022082F04AtanSeries q11EdgeS001G022082F04AtanShifted
    q11EdgeS001G022082F04AtanIndex_exact q11EdgeS001G022082F04AtanRatio_exact q11EdgeS001G022082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04AtanSeries.lo = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c02c04bb672c20e
  have hBridge5 : q11EdgeS001G022082F04AtanSeries.hi = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d0e092f82fddcaf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082F04AtanSeries.lo) = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082F04AtanSeries.hi) = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082F04AtanShifted.lo = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00bd4cba133e3782
  have hBridge17 : q11EdgeS001G022082F04AtanShifted.hi = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b79a0c38cff0aae
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082F04AtanSeries.lo) = q11EdgeS001G022082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082F04AtanSeries.hi) = q11EdgeS001G022082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2b92bde3c2bf6d41 : q11EdgeS001G022082F04AtanPositive.lo = N3.frac (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f39e434ddf3220ee : q11EdgeS001G022082F04AtanPositive.hi = N3.frac (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F04AtanPositive_exact : atanP q11EdgeS001G022082F04AtanMagnitude = q11EdgeS001G022082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082F04AtanMagnitude q11EdgeS001G022082F04AtanReduced q11EdgeS001G022082F04AtanShifted q11EdgeS001G022082F04AtanPositive
    q11EdgeS001G022082F04AtanReduced_exact q11EdgeS001G022082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04AtanMagnitude = N3.frac (2161378418687745987181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (2161378418687745987181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2127047273975245987180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082F04AtanShifted.lo = N3.frac (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00bd4cba133e3782
  have hBridge24 : q11EdgeS001G022082F04AtanShifted.hi = N3.frac (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b79a0c38cff0aae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (37779128359330533621301583481540319605467953162010895789246362634737805873354228499402292786757394994936826271591643986648728166035223411181381794039788634003 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F04AtanShifted.hi) = N3.frac (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (37779128357167161875931101647214156473247220418053157962201031924187433454195224070667571020206703026118526926031407113337803251124924755200885834492939698285 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F04AtanShifted.lo) = N3.frac (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082F04AtanPositive.lo = N3.frac (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b92bde3c2bf6d41
  have hBridge46 : q11EdgeS001G022082F04AtanPositive.hi = N3.frac (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39e434ddf3220ee
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F04AtanShifted.hi) = q11EdgeS001G022082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F04AtanShifted.lo) = q11EdgeS001G022082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082F04AtanValue_exact : atanI q11EdgeS001G022082F04AtanArgument = q11EdgeS001G022082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082F04AtanArgument q11EdgeS001G022082F04AtanMagnitude q11EdgeS001G022082F04AtanPositive q11EdgeS001G022082F04AtanValue
    q11EdgeS001G022082F04AtanMagnitude_exact q11EdgeS001G022082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04AtanArgument = N3.frac (2161378418687745987181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (2161378418687745987181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161378418687745987181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F04AtanPositive.lo = N3.frac (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b92bde3c2bf6d41
  have hBridge10 : q11EdgeS001G022082F04AtanPositive.hi = N3.frac (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39e434ddf3220ee
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1709645748721 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10889676718196250588446444604079624129156912842321773642448188857780455684998445937685956951314959156270039282981432156937934388540686184695236074746162092316365288441380864 rfl
  have hInt13 : (352725916611987562330757658434685574677360171490425887470738893418638823096782614412155249479755020317743804179443639907999534265821531581892164129770565290439009199774151389 : Int) * 1099511627776 < ((1709645748721 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 215956292409006381003467601386072997119456380948462616268743902951281616405845500715724660446870198934286407927058480764000821490089171553900430887197594707683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G022082F04AtanPositive.lo) = N3.frac (1709645748721) 1099511627776 := root129_rdn_cert (1709645748721 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1709645748723 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10889677965452358834945519182156982983920680303405894439154118723455051108649837754677615395129584710729231641787236021309302987404612924462255948539322500452188709084725247 rfl
  have hInt17 : (352725916612193877538931767300471406554441744583684387720216721193454253646493356635110350047743142407045927623333849763060978622205431198374880671419082710361197434486213923 : Int) * 1099511627776 ≤ (1709645748723 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 215956291161750272756968526807995638264692613487378495472037973085607020982194108898733002003055573379827215568252676899629452891225244814133411013404434299547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G022082F04AtanPositive.hi) = N3.frac (1709645748723) 1099511627776 := root129_rup_cert (1709645748723 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082F04AtanValue.lo = N3.frac (1709645748721) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082F04AtanValue.hi = N3.frac (1709645748723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709645748721 : Int) * 1099511627776 = (1709645748721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082F04AtanPositive.lo) = q11EdgeS001G022082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709645748723 : Int) * 1099511627776 = (1709645748723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082F04AtanPositive.hi) = q11EdgeS001G022082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082F04 : EV := ⟨⟨((7256580021619 : Rat) / 1099511627776), ((7256580021851 : Rat) / 1099511627776)⟩, ⟨((265494164981 : Rat) / 137438953472), ((4247906639763 : Rat) / 2199023255552)⟩, ⟨((1709645748721 : Rat) / 1099511627776), ((1709645748723 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082F04AtU_exact : edge q11EdgeS001G022082F04U q11EdgeS001G022082Y = q11EdgeS001G022082F04 := by
  refine q11Edge082_exact q11EdgeS001G022082F04U q11EdgeS001G022082Y q11EdgeS001G022082F04LogArgument q11EdgeS001G022082F04AtanArgument q11EdgeS001G022082F04LogValue q11EdgeS001G022082F04AtanValue q11EdgeS001G022082F04
    q11EdgeS001G022082F04LogArgument_exact q11EdgeS001G022082F04AtanArgument_exact q11EdgeS001G022082F04LogValue_exact q11EdgeS001G022082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F04U = N3.frac (2161378418687745987181) (313219209776942845000) := rfl
  have hBridge5 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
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
  have hInt17 : 0 < (313219209776942845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313219209776942844999 rfl
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (2161378418687745987181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161378418687745987181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082F04LogValue.lo = N3.frac (265494164981) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G022082F04LogValue.hi = N3.frac (4247906639763) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (265494164981 : Int) * (137438953472 : Int) = (265494164981 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) = N3.frac (265494164981) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247906639763 : Int) * (2199023255552 : Int) = (4247906639763 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) = N3.frac (4247906639763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082F04AtanValue.lo = N3.frac (1709645748721) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082F04AtanValue.hi = N3.frac (1709645748723) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((265494164981 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (128055211509 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) - (1 : Rat)) = N3.frac (128055211509) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43048520399069855172358307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2161378418687745987181 : Int) * (128055211509 : Int) * (43048520399069855172358307840000 : Int) = (276775770556047270614928957666129 : Int) * 313219209776942845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) - (1 : Rat))) = N3.frac (276775770556047270614928957666129) (43048520399069855172358307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1709645748721 : Int) * (2152426019953492758617915392 : Int) = (366838097540319142423203125 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.lo) = N3.frac (366838097540319142423203125) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43048520399069855172358307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43048520399069855172358307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((276775770556047270614928957666129 : Int) * 2152426019953492758617915392 + (366838097540319142423203125 : Int) * 43048520399069855172358307840000) * (43048520399069855172358307840000 : Int) = (284112532506853653463393020166129 : Int) * 43048520399069855172358307840000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.lo)) = N3.frac (284112532506853653463393020166129) (43048520399069855172358307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247906639763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048883384211 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048883384211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2161378418687745987181 : Int) * (2048883384211 : Int) * (688776326385117682757732925440000 : Int) = (4428412329041568683890942303799191 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) - (1 : Rat))) = N3.frac (4428412329041568683890942303799191) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1709645748723 : Int) * (2152426019953492758617915392 : Int) = (366838097540748281732109375 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.hi) = N3.frac (366838097540748281732109375) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4428412329041568683890942303799191 : Int) * 2152426019953492758617915392 + (366838097540748281732109375 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (4545800520254608134045217303799191 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.hi)) = N3.frac (4545800520254608134045217303799191) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43048520399069855172358307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7256580021619 : Int) * 43048520399069855172358307840000 ≤ (284112532506853653463393020166129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24082241624831154095833537839104 rfl
  have hInt80 : (284112532506853653463393020166129 : Int) * 1099511627776 < ((7256580021619 : Int)+1) * 43048520399069855172358307840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18966278774238701076524770000895 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.lo))) = N3.frac (7256580021619) 1099511627776 := root129_rdn_cert (7256580021619 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7256580021851 : Int)-1) * 688776326385117682757732925440000 < (4545800520254608134045217303799191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651841568135920942030784577929215 rfl
  have hInt84 : (4545800520254608134045217303799191 : Int) * 1099511627776 ≤ (7256580021851 : Int) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36934758249196740726948347510784 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.hi))) = N3.frac (7256580021851) 1099511627776 := root129_rup_cert (7256580021851 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082F04.g.lo = N3.frac (7256580021619) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7256580021619 : Int) * 1099511627776 = (7256580021619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.lo))) = q11EdgeS001G022082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082F04.g.hi = N3.frac (7256580021851) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7256580021851 : Int) * 1099511627776 = (7256580021851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F04AtanValue.hi))) = q11EdgeS001G022082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082F04.l.lo = N3.frac (265494164981) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265494164981 : Int) * 137438953472 = (265494164981 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.lo) = q11EdgeS001G022082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082F04.l.hi = N3.frac (4247906639763) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247906639763 : Int) * 2199023255552 = (4247906639763 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F04LogValue.hi) = q11EdgeS001G022082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082F04.a.lo = N3.frac (1709645748721) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709645748721 : Int) * 1099511627776 = (1709645748721 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082F04AtanValue.lo = q11EdgeS001G022082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082F04.a.hi = N3.frac (1709645748723) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709645748723 : Int) * 1099511627776 = (1709645748723 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082F04AtanValue.hi = q11EdgeS001G022082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082F04_exact : edge (q11EdgeS001G022082X + frequencyEdge 4) q11EdgeS001G022082Y = q11EdgeS001G022082F04 := by
  rw [q11EdgeS001G022082F04U_exact]
  exact q11EdgeS001G022082F04AtU_exact

end Li2Lean.P0.Q11Data
end
