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
def q11EdgeS001G022082P04U : Rat := ((516977567358796050931 : Rat) / 313219209776942845000)
def q11EdgeS001G022082P04LogArgument : Rat := ((268444432649489124755423785917680745966761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082P04AtanArgument : Rat := ((516977567358796050931 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082P04U_exact : q11EdgeS001G022082X - pinnedEdge 4 = q11EdgeS001G022082P04U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (24 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (516977567358796050931 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 4) = N3.frac (516977567358796050931) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P04U = N3.frac (516977567358796050931) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (516977567358796050931 : Int) * 313219209776942845000 = (516977567358796050931 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 4) = q11EdgeS001G022082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P04LogArgument_exact : q11EdgeS001G022082P04U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P04LogArgument := by
  have hBridge1 : q11EdgeS001G022082P04U = N3.frac (516977567358796050931) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516977567358796050931 : Int) * (516977567358796050931 : Int) * (98106273373292528301859394396694025000000 : Int) = (267265805152218508047767535917680745966761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082P04U * q11EdgeS001G022082P04U) = N3.frac (267265805152218508047767535917680745966761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04U ^ 2) = (q11EdgeS001G022082P04U * q11EdgeS001G022082P04U) := pow_two q11EdgeS001G022082P04U
  have hBridge8 : (q11EdgeS001G022082P04U ^ 2) = N3.frac (267265805152218508047767535917680745966761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((267265805152218508047767535917680745966761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (268444432649489124755423785917680745966761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P04U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (268444432649489124755423785917680745966761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P04LogArgument = N3.frac (268444432649489124755423785917680745966761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268444432649489124755423785917680745966761 : Int) * 98106273373292528301859394396694025000000 = (268444432649489124755423785917680745966761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P04U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P04AtanArgument_exact : q11EdgeS001G022082P04U / q11EdgeS001G022082Y = q11EdgeS001G022082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P04U = N3.frac (516977567358796050931) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (516977567358796050931 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (516977567358796050931 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P04U / q11EdgeS001G022082Y) = N3.frac (516977567358796050931) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P04AtanArgument = N3.frac (516977567358796050931) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516977567358796050931 : Int) * 34331144712500000000 = (516977567358796050931 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P04U / q11EdgeS001G022082Y) = q11EdgeS001G022082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P04LogK : Int := 2
def q11EdgeS001G022082P04LogDown : Rat := ((47008617059 : Rat) / 68719476736)
def q11EdgeS001G022082P04LogUp : Rat := ((752137872945 : Rat) / 1099511627776)
def q11EdgeS001G022082P04LogY : Rat := ((-21710859677 : Rat) / 115728093795)
theorem q11EdgeS001G022082P04LogK_exact : logRed q11EdgeS001G022082P04LogArgument = q11EdgeS001G022082P04LogK := by
  have hBridge1 : q11EdgeS001G022082P04LogArgument = N3.frac (268444432649489124755423785917680745966761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22513891392826624748445324126728560685159 : Int) * 268444432649489124755423785917680745966761 + (61603897425430534370129528302186498896800 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P04LogArgument.num = (268444432649489124755423785917680745966761 : Int) ∧ q11EdgeS001G022082P04LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (-22513891392826624748445324126728560685159) (61603897425430534370129528302186498896800) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268444432649489124755423785917680745966761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268444432649489124755423785917680745966761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268444432649489124755423785917680745966761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196212546746585056603718788793388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268444432649489124755423785917680745966761 : Int) * 1 * (196212546746585056603718788793388050000000 : Int) = (268444432649489124755423785917680745966761 : Int) * 98106273373292528301859394396694025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P04LogArgument / pow2z (1 : Int)) = N3.frac (268444432649489124755423785917680745966761) (196212546746585056603718788793388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196212546746585056603718788793388050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196212546746585056603718788793388049999999 rfl
  have hInt41 : (4 : Int) * 196212546746585056603718788793388050000000 < (268444432649489124755423785917680745966761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20483110962127147851396202579490037900282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268444432649489124755423785917680745966761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G022082P04LogDown_exact : rdn (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK) = q11EdgeS001G022082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogArgument = N3.frac (268444432649489124755423785917680745966761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268444432649489124755423785917680745966761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (268444432649489124755423785917680745966761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK) = N3.frac (268444432649489124755423785917680745966761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392425093493170113207437577586776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752137872944 : Int) * 392425093493170113207437577586776100000000 ≤ (268444432649489124755423785917680745966761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41284275251763692283958500231495500353536 rfl
  have hInt18 : (268444432649489124755423785917680745966761 : Int) * 1099511627776 < ((752137872944 : Int)+1) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351140818241406420923479077355280599646463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK)) = N3.frac (752137872944) 1099511627776 := root129_rdn_cert (752137872944 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P04LogDown = N3.frac (47008617059) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752137872944 : Int) * 68719476736 = (47008617059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK)) = q11EdgeS001G022082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P04LogUp_exact : rup (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK) = q11EdgeS001G022082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogArgument = N3.frac (268444432649489124755423785917680745966761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268444432649489124755423785917680745966761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (268444432649489124755423785917680745966761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK) = N3.frac (268444432649489124755423785917680745966761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392425093493170113207437577586776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752137872945 : Int)-1) * 392425093493170113207437577586776100000000 < (268444432649489124755423785917680745966761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41284275251763692283958500231495500353535 rfl
  have hInt18 : (268444432649489124755423785917680745966761 : Int) * 1099511627776 ≤ (752137872945 : Int) * 392425093493170113207437577586776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351140818241406420923479077355280599646464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK)) = N3.frac (752137872945) 1099511627776 := root129_rup_cert (752137872945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P04LogUp = N3.frac (752137872945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752137872945 : Int) * 1099511627776 = (752137872945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P04LogArgument / pow2z q11EdgeS001G022082P04LogK)) = q11EdgeS001G022082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P04LogY_exact : logCoordinate q11EdgeS001G022082P04LogDown = q11EdgeS001G022082P04LogY := by
  have hBridge1 : q11EdgeS001G022082P04LogDown = N3.frac (47008617059) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((47008617059 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21710859677 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P04LogDown - (1 : Rat)) = N3.frac (-21710859677) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((47008617059 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115728093795 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P04LogDown + (1 : Rat)) = N3.frac (115728093795) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21710859677 : Int) * 68719476736 * (115728093795 : Int) = (-21710859677 : Int) * 68719476736 * (115728093795 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P04LogDown - (1 : Rat)) / (q11EdgeS001G022082P04LogDown + (1 : Rat))) = N3.frac (-21710859677) (115728093795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P04LogDown = ((q11EdgeS001G022082P04LogDown - (1 : Rat)) / (q11EdgeS001G022082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P04LogDown = N3.frac (-21710859677) (115728093795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt23 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21710859677 : Int) * 115728093795 = (-21710859677 : Int) * 115728093795 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P04LogDown = q11EdgeS001G022082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P04LogH0 : Rat := ((11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956 : Rat) / 11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375)
def q11EdgeS001G022082P04LogH1 : Rat := ((281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789 : Rat) / 825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375)
def q11EdgeS001G022082P04LogH2 : Rat := ((12650708561467032312877322314444346956465756798383029697541919763616 : Rat) / 61659822315047453875370263690108626184456092506245142611492817484375)
def q11EdgeS001G022082P04LogH3 : Rat := ((676220156298907925530799731340372791636842829 : Rat) / 4603887146836741040426141728612151554230249375)
def q11EdgeS001G022082P04LogH4 : Rat := ((5613524499218405682268 : Rat) / 49107636209222497507425)
def q11EdgeS001G022082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P04LogP1 : Rat := ((471361427914384544329 : Rat) / 13392991693424317502025)
def q11EdgeS001G022082P04LogP2 : Rat := ((222181595725487537119423489873752966060241 : Rat) / 179372226500132767808810716699174735879100625)
def q11EdgeS001G022082P04LogP3 : Rat := ((104727834217462322933066941404524768971028317332012669148923289 : Rat) / 2402330739547303397741698585328907513680107500243317244603616265625)
def q11EdgeS001G022082P04LogP4 : Rat := ((49364661479123981825962599436840441341659353449394050658303374500766660853240978081 : Rat) / 32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625)
def q11EdgeS001G022082P04LogP5 : Rat := ((23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649 : Rat) / 430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625)
def q11EdgeS001G022082P04LogP6 : Rat := ((10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521 : Rat) / 5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625)
theorem q11EdgeS001G022082P04LogH6_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 6 0 = q11EdgeS001G022082P04LogH6 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P04LogH5_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 5 1 = q11EdgeS001G022082P04LogH5 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (471361427914384544329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13392991693424317502025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH6)) = q11EdgeS001G022082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 5 0 q11EdgeS001G022082P04LogH6 q11EdgeS001G022082P04LogH5 q11EdgeS001G022082P04LogH6_exact hBridge32
theorem q11EdgeS001G022082P04LogH4_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 4 2 = q11EdgeS001G022082P04LogH4 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH4 = N3.frac (5613524499218405682268) (49107636209222497507425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147322908627667492522275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (471361427914384544329 : Int) * (1 : Int) * (147322908627667492522275 : Int) = (471361427914384544329 : Int) * 13392991693424317502025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH5) = N3.frac (471361427914384544329) (147322908627667492522275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147322908627667492522275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49107636209222497507425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147322908627667492522275 + (471361427914384544329 : Int) * 9) * (49107636209222497507425 : Int) = (5613524499218405682268 : Int) * 9 * 147322908627667492522275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH5)) = N3.frac (5613524499218405682268) (49107636209222497507425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49107636209222497507425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49107636209222497507425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5613524499218405682268 : Int) * 49107636209222497507425 = (5613524499218405682268 : Int) * 49107636209222497507425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH5)) = q11EdgeS001G022082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 4 1 q11EdgeS001G022082P04LogH5 q11EdgeS001G022082P04LogH4 q11EdgeS001G022082P04LogH5_exact hBridge32
theorem q11EdgeS001G022082P04LogH3_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 3 3 = q11EdgeS001G022082P04LogH3 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH3 = N3.frac (676220156298907925530799731340372791636842829) (4603887146836741040426141728612151554230249375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P04LogH4 = N3.frac (5613524499218405682268) (49107636209222497507425) := rfl
  have hInt19 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49107636209222497507425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (657698163833820148632305961230307364890035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (471361427914384544329 : Int) * (5613524499218405682268 : Int) * (657698163833820148632305961230307364890035625 : Int) = (2645998923583968128356252872866489535258172 : Int) * 13392991693424317502025 * 49107636209222497507425 := rfl
  have hBridge23 : ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH4) = N3.frac (2645998923583968128356252872866489535258172) (657698163833820148632305961230307364890035625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (657698163833820148632305961230307364890035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4603887146836741040426141728612151554230249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 657698163833820148632305961230307364890035625 + (2645998923583968128356252872866489535258172 : Int) * 7) * (4603887146836741040426141728612151554230249375 : Int) = (676220156298907925530799731340372791636842829 : Int) * 7 * 657698163833820148632305961230307364890035625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH4)) = N3.frac (676220156298907925530799731340372791636842829) (4603887146836741040426141728612151554230249375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4603887146836741040426141728612151554230249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4603887146836741040426141728612151554230249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676220156298907925530799731340372791636842829 : Int) * 4603887146836741040426141728612151554230249375 = (676220156298907925530799731340372791636842829 : Int) * 4603887146836741040426141728612151554230249375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH4)) = q11EdgeS001G022082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 3 2 q11EdgeS001G022082P04LogH4 q11EdgeS001G022082P04LogH3 q11EdgeS001G022082P04LogH4_exact hBridge32
theorem q11EdgeS001G022082P04LogH2_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 2 4 = q11EdgeS001G022082P04LogH2 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH2 = N3.frac (12650708561467032312877322314444346956465756798383029697541919763616) (61659822315047453875370263690108626184456092506245142611492817484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P04LogH3 = N3.frac (676220156298907925530799731340372791636842829) (4603887146836741040426141728612151554230249375) := rfl
  have hInt19 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4603887146836741040426141728612151554230249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61659822315047453875370263690108626184456092506245142611492817484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (471361427914384544329 : Int) * (676220156298907925530799731340372791636842829 : Int) * (61659822315047453875370263690108626184456092506245142611492817484375 : Int) = (318744098457541537803269576422621719574538297134001175243356266741 : Int) * 13392991693424317502025 * 4603887146836741040426141728612151554230249375 := rfl
  have hBridge23 : ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH3) = N3.frac (318744098457541537803269576422621719574538297134001175243356266741) (61659822315047453875370263690108626184456092506245142611492817484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61659822315047453875370263690108626184456092506245142611492817484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61659822315047453875370263690108626184456092506245142611492817484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61659822315047453875370263690108626184456092506245142611492817484375 + (318744098457541537803269576422621719574538297134001175243356266741 : Int) * 5) * (61659822315047453875370263690108626184456092506245142611492817484375 : Int) = (12650708561467032312877322314444346956465756798383029697541919763616 : Int) * 5 * 61659822315047453875370263690108626184456092506245142611492817484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH3)) = N3.frac (12650708561467032312877322314444346956465756798383029697541919763616) (61659822315047453875370263690108626184456092506245142611492817484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61659822315047453875370263690108626184456092506245142611492817484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61659822315047453875370263690108626184456092506245142611492817484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12650708561467032312877322314444346956465756798383029697541919763616 : Int) * 61659822315047453875370263690108626184456092506245142611492817484375 = (12650708561467032312877322314444346956465756798383029697541919763616 : Int) * 61659822315047453875370263690108626184456092506245142611492817484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH3)) = q11EdgeS001G022082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 2 3 q11EdgeS001G022082P04LogH3 q11EdgeS001G022082P04LogH2 q11EdgeS001G022082P04LogH3_exact hBridge32
theorem q11EdgeS001G022082P04LogH1_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 1 5 = q11EdgeS001G022082P04LogH1 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH1 = N3.frac (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789) (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P04LogH2 = N3.frac (12650708561467032312877322314444346956465756798383029697541919763616) (61659822315047453875370263690108626184456092506245142611492817484375) := rfl
  have hInt19 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61659822315047453875370263690108626184456092506245142611492817484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (471361427914384544329 : Int) * (12650708561467032312877322314444346956465756798383029697541919763616 : Int) * (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) = (5963056051661829947868976551241679416853663847738695201198338226090883434461895553333664 : Int) * 13392991693424317502025 * 61659822315047453875370263690108626184456092506245142611492817484375 := rfl
  have hBridge23 : ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH2) = N3.frac (5963056051661829947868976551241679416853663847738695201198338226090883434461895553333664) (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 + (5963056051661829947868976551241679416853663847738695201198338226090883434461895553333664 : Int) * 3) * (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) = (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789 : Int) * 3 * 825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH2)) = N3.frac (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789) (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789 : Int) * 825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 = (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789 : Int) * 825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH2)) = q11EdgeS001G022082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 1 4 q11EdgeS001G022082P04LogH2 q11EdgeS001G022082P04LogH1 q11EdgeS001G022082P04LogH2_exact hBridge32
theorem q11EdgeS001G022082P04LogH0_exact : hsum (q11EdgeS001G022082P04LogY ^ 2) 0 6 = q11EdgeS001G022082P04LogH0 := by
  have hBridge1 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt2 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge6 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge8 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P04LogH0 = N3.frac (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956) (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P04LogH1 = N3.frac (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789) (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375) := rfl
  have hInt19 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (471361427914384544329 : Int) * (281232885412811803425755938917434303655858725055363249092153635400290233323819977042786789 : Int) * (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) = (132562334444665459523731599855939233939360608854652474236381211904220345428433925982145441729683741996066069581 : Int) * 13392991693424317502025 * 825809488083449920433660887098577872717015183622873661672865891522598049668074244468359375 := rfl
  have hBridge23 : ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH1) = N3.frac (132562334444665459523731599855939233939360608854652474236381211904220345428433925982145441729683741996066069581) (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 + (132562334444665459523731599855939233939360608854652474236381211904220345428433925982145441729683741996066069581 : Int) * 1) * (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) = (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956 : Int) * 1 * 11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH1)) = N3.frac (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956) (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956 : Int) * 11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 = (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956 : Int) * 11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P04LogY ^ 2) * q11EdgeS001G022082P04LogH1)) = q11EdgeS001G022082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 0 5 q11EdgeS001G022082P04LogH1 q11EdgeS001G022082P04LogH0 q11EdgeS001G022082P04LogH1_exact hBridge32
theorem q11EdgeS001G022082P04LogP0_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P04LogP0 := by
  have hBridge1 : q11EdgeS001G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P04LogP1_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P04LogP1 := by
  have hBridge1 : q11EdgeS001G022082P04LogP1 = N3.frac (471361427914384544329) (13392991693424317502025) := rfl
  have hBridge2 : q11EdgeS001G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt4 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge8 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge10 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (471361427914384544329 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 1 * 13392991693424317502025 := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogP0 * (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (471361427914384544329 : Int) * 13392991693424317502025 = (471361427914384544329 : Int) * 13392991693424317502025 := rfl
  have hBridge19 : (q11EdgeS001G022082P04LogP0 * (q11EdgeS001G022082P04LogY ^ 2)) = q11EdgeS001G022082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 0 q11EdgeS001G022082P04LogP0 q11EdgeS001G022082P04LogP1 q11EdgeS001G022082P04LogP0_exact hBridge19
theorem q11EdgeS001G022082P04LogP2_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P04LogP2 := by
  have hBridge1 : q11EdgeS001G022082P04LogP2 = N3.frac (222181595725487537119423489873752966060241) (179372226500132767808810716699174735879100625) := rfl
  have hBridge2 : q11EdgeS001G022082P04LogP1 = N3.frac (471361427914384544329) (13392991693424317502025) := rfl
  have hBridge3 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt4 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge8 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge10 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge9.trans hBridge8
  have hInt11 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179372226500132767808810716699174735879100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (471361427914384544329 : Int) * (471361427914384544329 : Int) * (179372226500132767808810716699174735879100625 : Int) = (222181595725487537119423489873752966060241 : Int) * 13392991693424317502025 * 13392991693424317502025 := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogP1 * (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (222181595725487537119423489873752966060241) (179372226500132767808810716699174735879100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179372226500132767808810716699174735879100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179372226500132767808810716699174735879100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222181595725487537119423489873752966060241 : Int) * 179372226500132767808810716699174735879100625 = (222181595725487537119423489873752966060241 : Int) * 179372226500132767808810716699174735879100625 := rfl
  have hBridge19 : (q11EdgeS001G022082P04LogP1 * (q11EdgeS001G022082P04LogY ^ 2)) = q11EdgeS001G022082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 1 q11EdgeS001G022082P04LogP1 q11EdgeS001G022082P04LogP2 q11EdgeS001G022082P04LogP1_exact hBridge19
theorem q11EdgeS001G022082P04LogP3_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P04LogP3 := by
  have hBridge1 : q11EdgeS001G022082P04LogP3 = N3.frac (104727834217462322933066941404524768971028317332012669148923289) (2402330739547303397741698585328907513680107500243317244603616265625) := rfl
  have hBridge2 : q11EdgeS001G022082P04LogP2 = N3.frac (222181595725487537119423489873752966060241) (179372226500132767808810716699174735879100625) := rfl
  have hBridge3 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt4 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge8 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge10 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge9.trans hBridge8
  have hInt11 : (179372226500132767808810716699174735879100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2402330739547303397741698585328907513680107500243317244603616265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222181595725487537119423489873752966060241 : Int) * (471361427914384544329 : Int) * (2402330739547303397741698585328907513680107500243317244603616265625 : Int) = (104727834217462322933066941404524768971028317332012669148923289 : Int) * 179372226500132767808810716699174735879100625 * 13392991693424317502025 := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogP2 * (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (104727834217462322933066941404524768971028317332012669148923289) (2402330739547303397741698585328907513680107500243317244603616265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2402330739547303397741698585328907513680107500243317244603616265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2402330739547303397741698585328907513680107500243317244603616265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104727834217462322933066941404524768971028317332012669148923289 : Int) * 2402330739547303397741698585328907513680107500243317244603616265625 = (104727834217462322933066941404524768971028317332012669148923289 : Int) * 2402330739547303397741698585328907513680107500243317244603616265625 := rfl
  have hBridge19 : (q11EdgeS001G022082P04LogP2 * (q11EdgeS001G022082P04LogY ^ 2)) = q11EdgeS001G022082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 2 q11EdgeS001G022082P04LogP2 q11EdgeS001G022082P04LogP3 q11EdgeS001G022082P04LogP2_exact hBridge19
theorem q11EdgeS001G022082P04LogP4_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P04LogP4 := by
  have hBridge1 : q11EdgeS001G022082P04LogP4 = N3.frac (49364661479123981825962599436840441341659353449394050658303374500766660853240978081) (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625) := rfl
  have hBridge2 : q11EdgeS001G022082P04LogP3 = N3.frac (104727834217462322933066941404524768971028317332012669148923289) (2402330739547303397741698585328907513680107500243317244603616265625) := rfl
  have hBridge3 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt4 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge8 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge10 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge9.trans hBridge8
  have hInt11 : (2402330739547303397741698585328907513680107500243317244603616265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104727834217462322933066941404524768971028317332012669148923289 : Int) * (471361427914384544329 : Int) * (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 : Int) = (49364661479123981825962599436840441341659353449394050658303374500766660853240978081 : Int) * 2402330739547303397741698585328907513680107500243317244603616265625 * 13392991693424317502025 := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogP3 * (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (49364661479123981825962599436840441341659353449394050658303374500766660853240978081) (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49364661479123981825962599436840441341659353449394050658303374500766660853240978081 : Int) * 32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 = (49364661479123981825962599436840441341659353449394050658303374500766660853240978081 : Int) * 32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 := rfl
  have hBridge19 : (q11EdgeS001G022082P04LogP3 * (q11EdgeS001G022082P04LogY ^ 2)) = q11EdgeS001G022082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 3 q11EdgeS001G022082P04LogP3 q11EdgeS001G022082P04LogP4 q11EdgeS001G022082P04LogP3_exact hBridge19
theorem q11EdgeS001G022082P04LogP5_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P04LogP5 := by
  have hBridge1 : q11EdgeS001G022082P04LogP5 = N3.frac (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649) (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625) := rfl
  have hBridge2 : q11EdgeS001G022082P04LogP4 = N3.frac (49364661479123981825962599436840441341659353449394050658303374500766660853240978081) (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625) := rfl
  have hBridge3 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt4 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge8 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge10 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge9.trans hBridge8
  have hInt11 : (32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49364661479123981825962599436840441341659353449394050658303374500766660853240978081 : Int) * (471361427914384544329 : Int) * (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 : Int) = (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649 : Int) * 32174395639614931964947826770074462573390201959332740065176593176205118818236658875390625 * 13392991693424317502025 := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogP4 * (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649) (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649 : Int) * 430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 = (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649 : Int) * 430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 := rfl
  have hBridge19 : (q11EdgeS001G022082P04LogP4 * (q11EdgeS001G022082P04LogY ^ 2)) = q11EdgeS001G022082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 4 q11EdgeS001G022082P04LogP4 q11EdgeS001G022082P04LogP5 q11EdgeS001G022082P04LogP4_exact hBridge19
theorem q11EdgeS001G022082P04LogP6_exact : (q11EdgeS001G022082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P04LogP6 := by
  have hBridge1 : q11EdgeS001G022082P04LogP6 = N3.frac (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521) (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625) := rfl
  have hBridge2 : q11EdgeS001G022082P04LogP5 = N3.frac (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649) (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625) := rfl
  have hBridge3 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hInt4 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge8 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge10 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge9.trans hBridge8
  have hInt11 : (430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23268597323310094275951917787207395669966046361476193312173101375953059426935266048581515672425461852649 : Int) * (471361427914384544329 : Int) * (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 : Int) = (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521 : Int) * 430911413542310364712271871174267284951384797671320995246832719887210009303748565912153861864365920746103515625 * 13392991693424317502025 := rfl
  have hBridge15 : (q11EdgeS001G022082P04LogP5 * (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521) (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521 : Int) * 5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 = (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521 : Int) * 5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 := rfl
  have hBridge19 : (q11EdgeS001G022082P04LogP5 * (q11EdgeS001G022082P04LogY ^ 2)) = q11EdgeS001G022082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04LogY ^ 2) 5 q11EdgeS001G022082P04LogP5 q11EdgeS001G022082P04LogP6 q11EdgeS001G022082P04LogP5_exact hBridge19
def q11EdgeS001G022082P04LogPositive : QI := ⟨((553380147157 : Rat) / 549755813888), ((553380147971 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082P04LogPositive_exact : logPos q11EdgeS001G022082P04LogArgument q11EdgeS001G022082P04LogK = q11EdgeS001G022082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P04LogArgument q11EdgeS001G022082P04LogK q11EdgeS001G022082P04LogDown q11EdgeS001G022082P04LogUp q11EdgeS001G022082P04LogY q11EdgeS001G022082P04LogH0 q11EdgeS001G022082P04LogP6 q11EdgeS001G022082P04LogPositive
    q11EdgeS001G022082P04LogDown_exact q11EdgeS001G022082P04LogUp_exact q11EdgeS001G022082P04LogY_exact q11EdgeS001G022082P04LogH0_exact q11EdgeS001G022082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04LogDown = N3.frac (47008617059) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G022082P04LogUp = N3.frac (752137872945) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P04LogY = N3.frac (-21710859677) (115728093795) := rfl
  have hBridge7 : q11EdgeS001G022082P04LogH0 = N3.frac (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956) (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375) := rfl
  have hBridge8 : q11EdgeS001G022082P04LogP6 = N3.frac (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521) (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (47008617059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47008617058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115728093795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115728093794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21710859677 : Int) * 1 < (0 : Int) * 115728093795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21710859676 rfl
  have hBridge16 : q11EdgeS001G022082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082P04LogY) = N3.frac (21710859677) (115728093795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21710859677) (115728093795))
  have hInt18 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21710859677 : Int) * (11192621948697298153805376293328799547691570415751891352238421022342610584224647117727427896248409041146056303956 : Int) * (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) = (-243001444545877333166299688272643958202792754572153863595798138664127300211956303417822686189584523426820147677129975982212 : Int) * 115728093795 * 11060059614252632694281644693472860313752209806897238878002039810438390238796213191745282454518725299149990234375 := rfl
  have hBridge22 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0) = N3.frac (-243001444545877333166299688272643958202792754572153863595798138664127300211956303417822686189584523426820147677129975982212) (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-243001444545877333166299688272643958202792754572153863595798138664127300211956303417822686189584523426820147677129975982212 : Int) * (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) = (-486002889091754666332599376545287916405585509144307727191596277328254600423912606835645372379169046853640295354259951964424 : Int) * 1 * 1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) = N3.frac (-486002889091754666332599376545287916405585509144307727191596277328254600423912606835645372379169046853640295354259951964424) (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (667889162750066130013325331356303644500450997620542190791875114753536835664196843080382453299776272303922639301066446958036380742489110107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21710859677 : Int) * (10967919259880272162067117396047085896518121129594287279293866977117816126917570403475695667989923834941624336474828006577521 : Int) * (667889162750066130013325331356303644500450997620542190791875114753536835664196843080382453299776272303922639301066446958036380742489110107421875 : Int) = (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * 115728093795 * 5771192982173893673207592396396505810954898201868738304589778063695072509547134747916483240643843461518605403735246471127070556640625 := rfl
  have hBridge32 : ((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) = N3.frac (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717) (667889162750066130013325331356303644500450997620542190791875114753536835664196843080382453299776272303922639301066446958036380742489110107421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115728093795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21710859677 : Int) * (-21710859677 : Int) * (13392991693424317502025 : Int) = (471361427914384544329 : Int) * 115728093795 * 115728093795 := rfl
  have hBridge37 : (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) = N3.frac (471361427914384544329) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082P04LogY ^ 2) = (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogY) := pow_two q11EdgeS001G022082P04LogY
  have hBridge39 : (q11EdgeS001G022082P04LogY ^ 2) = N3.frac (471361427914384544329) (13392991693424317502025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13392991693424317502025 - (471361427914384544329 : Int) * 1) * (13392991693424317502025 : Int) = (12921630265509932957696 : Int) * 1 * 13392991693424317502025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2)) = N3.frac (12921630265509932957696) (13392991693424317502025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (667889162750066130013325331356303644500450997620542190791875114753536835664196843080382453299776272303922639301066446958036380742489110107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13392991693424317502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (644383048757851628341905998656878125149463426499023246199746000365672235176402492357022989485904660932063392941011485203559997033676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12921630265509932957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * 13392991693424317502025 * (644383048757851628341905998656878125149463426499023246199746000365672235176402492357022989485904660932063392941011485203559997033676800000000000 : Int) = (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * 667889162750066130013325331356303644500450997620542190791875114753536835664196843080382453299776272303922639301066446958036380742489110107421875 * (12921630265509932957696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))) = N3.frac (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717) (644383048757851628341905998656878125149463426499023246199746000365672235176402492357022989485904660932063392941011485203559997033676800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (644383048757851628341905998656878125149463426499023246199746000365672235176402492357022989485904660932063392941011485203559997033676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * (322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 : Int) = (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * 1 * 644383048757851628341905998656878125149463426499023246199746000365672235176402492357022989485904660932063392941011485203559997033676800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2)))) = N3.frac (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717) (322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G022082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G022082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752137872945 : Int) * 68719476736 - (47008617059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G022082P04LogUp - q11EdgeS001G022082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752137872944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47008617059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (752137872944 : Int) = (1 : Int) * 1099511627776 * (47008617059 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082P04LogUp - q11EdgeS001G022082P04LogDown) / q11EdgeS001G022082P04LogDown) = N3.frac (1) (752137872944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4961749475435457538232676189657961563650868384042478995738044202815676210858299191149077019041465889176888125645788436067411977159311360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-486002889091754666332599376545287916405585509144307727191596277328254600423912606835645372379169046853640295354259951964424 : Int) * 322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 - (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * 1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125) * (4961749475435457538232676189657961563650868384042478995738044202815676210858299191149077019041465889176888125645788436067411977159311360000000000 : Int) = (-1883984895911078827135360436525746898971780714627421449267045308406850752589395039934004561729744579648410594961362145201689289013365033090921173 : Int) * 1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 * 322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) = N3.frac (-1883984895911078827135360436525746898971780714627421449267045308406850752589395039934004561729744579648410594961362145201689289013365033090921173) (4961749475435457538232676189657961563650868384042478995738044202815676210858299191149077019041465889176888125645788436067411977159311360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4961749475435457538232676189657961563650868384042478995738044202815676210858299191149077019041465889176888125645788436067411977159311360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1883984895911078827135360436525746898971780714627421449267045308406850752589395039934004561729744579648410594961362145201689289013365033090921173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4961749475435457538232676189657961563650868384042478995738044202815676210858299191149077019041465889176888125645788436067411977159311360000000000) * (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 : Int) = (243870137850325741830115837745151245045419475663327073138178065452526487742076646726699012716489927102156723247518214228107073841426375547010405241976863 : Int) * 4961749475435457538232676189657961563650868384042478995738044202815676210858299191149077019041465889176888125645788436067411977159311360000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogK : Rat) * L2.lo)) = N3.frac (243870137850325741830115837745151245045419475663327073138178065452526487742076646726699012716489927102156723247518214228107073841426375547010405241976863) (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-486002889091754666332599376545287916405585509144307727191596277328254600423912606835645372379169046853640295354259951964424 : Int) * 322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 + (238122955999926284731208588041463916384070670732310303061575253586909075828194993575629101727686017030335315455653223693514191453520717 : Int) * 1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125) * (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 : Int) = (-9419924442884458911688154334022611936473460449990223953559439870551664710562977522127993798001841232178406352135172145837849996265639681612415447 : Int) * 1279959616416520195269509737233091202676848864921122498799940625383738045624220608145114367645310863003869503617084033203125 * 322191524378925814170952999328439062574731713249511623099873000182836117588201246178511494742952330466031696470505742601779998516838400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) = N3.frac (-9419924442884458911688154334022611936473460449990223953559439870551664710562977522127993798001841232178406352135172145837849996265639681612415447) (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752137872944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9419924442884458911688154334022611936473460449990223953559439870551664710562977522127993798001841232178406352135172145837849996265639681612415447 : Int) * 752137872944 + (1 : Int) * 24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000) * (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 : Int) = (-9419924442851474603531896380305775467109242368523329712372414214039931445166387867990871897497006247591108368029041210800927218488692481612415447 : Int) * 24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 * 752137872944 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogUp - q11EdgeS001G022082P04LogDown) / q11EdgeS001G022082P04LogDown)) = N3.frac (-9419924442851474603531896380305775467109242368523329712372414214039931445166387867990871897497006247591108368029041210800927218488692481612415447) (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9419924442851474603531896380305775467109242368523329712372414214039931445166387867990871897497006247591108368029041210800927218488692481612415447 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000) * (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 : Int) = (243870138208762456011702979318171885701005295648779779677233934708725189966080238266809439213172540799055506225723137803295434269498549064616504243652577 : Int) * 24808747377177287691163380948289807818254341920212394978690221014078381054291495955745385095207329445884440628228942180337059885796556800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogUp - q11EdgeS001G022082P04LogDown) / q11EdgeS001G022082P04LogDown)) + ((q11EdgeS001G022082P04LogK : Rat) * L2.hi)) = N3.frac (243870138208762456011702979318171885701005295648779779677233934708725189966080238266809439213172540799055506225723137803295434269498549064616504243652577) (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106760294314 : Int) * 242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 ≤ (243870137850325741830115837745151245045419475663327073138178065452526487742076646726699012716489927102156723247518214228107073841426375547010405241976863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112813394158434781593052009389003156088083823051829006342391312559522689730651569372572247768061502790281114846750109848736132714445078015383801260146688 rfl
  have hInt115 : (243870137850325741830115837745151245045419475663327073138178065452526487742076646726699012716489927102156723247518214228107073841426375547010405241976863 : Int) * 1099511627776 < ((1106760294314 : Int)+1) * 242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129459529446812168515965382684139498387056234762745163371380377031086500252663820820253778552322573829684125663298153631117967732786921984616198739853311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogK : Rat) * L2.lo))) = N3.frac (1106760294314) 1099511627776 := root129_rdn_cert (1106760294314 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106760295942 : Int)-1) * 242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 < (243870138208762456011702979318171885701005295648779779677233934708725189966080238266809439213172540799055506225723137803295434269498549064616504243652577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40101752899388632364640878855433044104027765761813006125521809051270900813549557801729074418542797586291455651257128204334375021382786133256653087178751 rfl
  have hInt119 : (243870138208762456011702979318171885701005295648779779677233934708725189966080238266809439213172540799055506225723137803295434269498549064616504243652577 : Int) * 1099511627776 ≤ (1106760295942 : Int) * 242272923605246950109017392073142654475140057814574169713771689590609189983315390192826026320384076619965240510048263479854100447232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202171170705858317744376513217709610371112292052761163588249880539338289169765832391096951901841279033673784858791135275519725425849213866743346912821248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogUp - q11EdgeS001G022082P04LogDown) / q11EdgeS001G022082P04LogDown)) + ((q11EdgeS001G022082P04LogK : Rat) * L2.hi))) = N3.frac (1106760295942) 1099511627776 := root129_rup_cert (1106760295942 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082P04LogPositive.lo = N3.frac (553380147157) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G022082P04LogPositive.hi = N3.frac (553380147971) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106760294314 : Int) * 549755813888 = (553380147157 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogK : Rat) * L2.lo))) = q11EdgeS001G022082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106760295942 : Int) * 549755813888 = (553380147971 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082P04LogY * q11EdgeS001G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P04LogY) * q11EdgeS001G022082P04LogP6) / ((1 : Rat) - (q11EdgeS001G022082P04LogY ^ 2))))) + ((q11EdgeS001G022082P04LogUp - q11EdgeS001G022082P04LogDown) / q11EdgeS001G022082P04LogDown)) + ((q11EdgeS001G022082P04LogK : Rat) * L2.hi))) = q11EdgeS001G022082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082P04LogValue : QI := ⟨((553380147157 : Rat) / 549755813888), ((553380147971 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082P04LogValue_exact : logI q11EdgeS001G022082P04LogArgument = q11EdgeS001G022082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P04LogArgument q11EdgeS001G022082P04LogK q11EdgeS001G022082P04LogPositive q11EdgeS001G022082P04LogValue q11EdgeS001G022082P04LogK_exact q11EdgeS001G022082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04LogArgument = N3.frac (268444432649489124755423785917680745966761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (268444432649489124755423785917680745966761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268444432649489124755423785917680745966760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P04LogPositive.lo = N3.frac (553380147157) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G022082P04LogPositive.hi = N3.frac (553380147971) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G022082P04LogValue.lo = N3.frac (553380147157) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G022082P04LogValue.hi = N3.frac (553380147971) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (553380147157 : Int) * 549755813888 = (553380147157 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G022082P04LogPositive.lo = q11EdgeS001G022082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (553380147971 : Int) * 549755813888 = (553380147971 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G022082P04LogPositive.hi = q11EdgeS001G022082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P04AtanMagnitude : Rat := ((516977567358796050931 : Rat) / 34331144712500000000)
def q11EdgeS001G022082P04AtanReduced : Rat := ((34331144712500000000 : Rat) / 516977567358796050931)
def q11EdgeS001G022082P04AtanRatio : Rat := ((34331144712500000000 : Rat) / 516977567358796050931)
def q11EdgeS001G022082P04AtanDown : Rat := ((73015726773 : Rat) / 1099511627776)
def q11EdgeS001G022082P04AtanUp : Rat := ((36507863387 : Rat) / 549755813888)
def q11EdgeS001G022082P04AtanIndex : Nat := 0
theorem q11EdgeS001G022082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P04AtanArgument = q11EdgeS001G022082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P04AtanArgument = N3.frac (516977567358796050931) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (516977567358796050931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516977567358796050931 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P04AtanMagnitude = N3.frac (516977567358796050931) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516977567358796050931 : Int) * 34331144712500000000 = (516977567358796050931 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082P04AtanArgument = q11EdgeS001G022082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P04AtanMagnitude = q11EdgeS001G022082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P04AtanMagnitude = N3.frac (516977567358796050931) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (516977567358796050931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482646422646296050930 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (516977567358796050931 : Int) = (34331144712500000000 : Int) * 1 * (516977567358796050931 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P04AtanMagnitude) = N3.frac (34331144712500000000) (516977567358796050931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P04AtanReduced = N3.frac (34331144712500000000) (516977567358796050931) := rfl
  have hInt14 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 516977567358796050931 = (34331144712500000000 : Int) * 516977567358796050931 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P04AtanMagnitude) = q11EdgeS001G022082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P04AtanIndex_exact : atIdx q11EdgeS001G022082P04AtanReduced = q11EdgeS001G022082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P04AtanReduced = N3.frac (34331144712500000000) (516977567358796050931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (516977567358796050931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516977567358796050930 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 516977567358796050931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242328409658796050930 rfl
  have hBridge13 : q11EdgeS001G022082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P04AtanIndex]
theorem q11EdgeS001G022082P04AtanRatio_exact : (q11EdgeS001G022082P04AtanReduced - (q11EdgeS001G022082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P04AtanReduced * ((q11EdgeS001G022082P04AtanIndex : Rat) / 4)) = q11EdgeS001G022082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P04AtanReduced = N3.frac (34331144712500000000) (516977567358796050931) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 516977567358796050931) * (516977567358796050931 : Int) = (34331144712500000000 : Int) * 516977567358796050931 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P04AtanReduced - ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (516977567358796050931) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 516977567358796050931 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P04AtanReduced * ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P04AtanReduced * ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (516977567358796050931 : Int) = (34331144712500000000 : Int) * 516977567358796050931 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P04AtanReduced - ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P04AtanReduced * ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (516977567358796050931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P04AtanRatio = N3.frac (34331144712500000000) (516977567358796050931) := rfl
  have hInt35 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (516977567358796050931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 516977567358796050931 = (34331144712500000000 : Int) * 516977567358796050931 := rfl
  have hBridge38 : ((q11EdgeS001G022082P04AtanReduced - ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P04AtanReduced * ((q11EdgeS001G022082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P04AtanDown_exact : rdn q11EdgeS001G022082P04AtanRatio = q11EdgeS001G022082P04AtanDown := by
  have hBridge1 : q11EdgeS001G022082P04AtanRatio = N3.frac (34331144712500000000) (516977567358796050931) := rfl
  have hInt2 : 0 < (516977567358796050931 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73015726773 : Int) * 516977567358796050931 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214234821390711724337 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((73015726773 : Int)+1) * 516977567358796050931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302742745968084326593 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P04AtanRatio) = N3.frac (73015726773) 1099511627776 := root129_rdn_cert (73015726773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73015726773 : Int) * 1099511627776 = (73015726773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P04AtanRatio) = q11EdgeS001G022082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P04AtanUp_exact : rup q11EdgeS001G022082P04AtanRatio = q11EdgeS001G022082P04AtanUp := by
  have hBridge1 : q11EdgeS001G022082P04AtanRatio = N3.frac (34331144712500000000) (516977567358796050931) := rfl
  have hInt2 : 0 < (516977567358796050931 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73015726774 : Int)-1) * 516977567358796050931 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214234821390711724336 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (73015726774 : Int) * 516977567358796050931 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302742745968084326594 rfl
  have hBridge5 : (rup q11EdgeS001G022082P04AtanRatio) = N3.frac (73015726774) 1099511627776 := root129_rup_cert (73015726774 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P04AtanUp = N3.frac (36507863387) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73015726774 : Int) * 549755813888 = (36507863387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P04AtanRatio) = q11EdgeS001G022082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P04AtanH0 : Rat := ((90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647 : Rat) / (35 * 2 ^ 400))
def q11EdgeS001G022082P04AtanH1 : Rat := ((74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691 : Rat) / (105 * 2 ^ 320))
def q11EdgeS001G022082P04AtanH2 : Rat := ((12329104105499383009236047799192125035237963259267960433409173637440878287 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G022082P04AtanH3 : Rat := ((1456506836436990074086594601439464944898504646501 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G022082P04AtanH4 : Rat := ((1204563849868656038256925 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G022082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P04AtanP1 : Rat := ((5331296356189388993529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G022082P04AtanP2 : Rat := ((28422720837518256438171198751517927603873841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G022082P04AtanP3 : Rat := ((151529948034049299125068969737107444652149821676920949348481374889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G022082P04AtanP4 : Rat := ((807851059807494496697504455591779870125697770538622194795128213684399680358829844093281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G022082P04AtanP5 : Rat := ((4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G022082P04AtanP6 : Rat := ((22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G022082P04AtanH6_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 6 0 = q11EdgeS001G022082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P04AtanH5_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 5 1 = q11EdgeS001G022082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5331296356189388993529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH6)) = q11EdgeS001G022082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P04AtanDown ^ 2) 5 0 q11EdgeS001G022082P04AtanH6 q11EdgeS001G022082P04AtanH5 q11EdgeS001G022082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19cb18e8ee924eae : q11EdgeS001G022082P04AtanH4 = N3.frac (1204563849868656038256925) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanH4_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 4 2 = q11EdgeS001G022082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH4 = N3.frac (1204563849868656038256925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19cb18e8ee924eae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5331296356189388993529 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-484663305108126272139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH5) = N3.frac (-484663305108126272139) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-484663305108126272139 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204563849868656038256925 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH5)) = N3.frac (1204563849868656038256925) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204563849868656038256925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204563849868656038256925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH5)) = q11EdgeS001G022082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P04AtanDown ^ 2) 4 1 q11EdgeS001G022082P04AtanH5 q11EdgeS001G022082P04AtanH4 q11EdgeS001G022082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd26b2f724df19bc : q11EdgeS001G022082P04AtanH3 = N3.frac (1456506836436990074086594601439464944898504646501) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanH3_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 3 3 = q11EdgeS001G022082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH3 = N3.frac (1456506836436990074086594601439464944898504646501) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd26b2f724df19bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P04AtanH4 = N3.frac (1204563849868656038256925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19cb18e8ee924eae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5331296356189388993529 : Int) * (1204563849868656038256925 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-713542984844692016727175896688296393918270925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH4) = N3.frac (-713542984844692016727175896688296393918270925) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-713542984844692016727175896688296393918270925 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1456506836436990074086594601439464944898504646501 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH4)) = N3.frac (1456506836436990074086594601439464944898504646501) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1456506836436990074086594601439464944898504646501 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1456506836436990074086594601439464944898504646501 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH4)) = q11EdgeS001G022082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P04AtanDown ^ 2) 3 2 q11EdgeS001G022082P04AtanH4 q11EdgeS001G022082P04AtanH3 q11EdgeS001G022082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad78c77b8536f23b : q11EdgeS001G022082P04AtanH2 = N3.frac (12329104105499383009236047799192125035237963259267960433409173637440878287) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanH2_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 2 4 = q11EdgeS001G022082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH2 = N3.frac (12329104105499383009236047799192125035237963259267960433409173637440878287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad78c77b8536f23b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P04AtanH3 = N3.frac (1456506836436990074086594601439464944898504646501) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd26b2f724df19bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-5331296356189388993529 : Int) * (1456506836436990074086594601439464944898504646501 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-7765069589861459569406941201660915110884803772274454688413954321492029 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH3) = N3.frac (-7765069589861459569406941201660915110884803772274454688413954321492029) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-7765069589861459569406941201660915110884803772274454688413954321492029 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12329104105499383009236047799192125035237963259267960433409173637440878287 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH3)) = N3.frac (12329104105499383009236047799192125035237963259267960433409173637440878287) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12329104105499383009236047799192125035237963259267960433409173637440878287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12329104105499383009236047799192125035237963259267960433409173637440878287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH3)) = q11EdgeS001G022082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P04AtanDown ^ 2) 2 3 q11EdgeS001G022082P04AtanH3 q11EdgeS001G022082P04AtanH2 q11EdgeS001G022082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_801f723adf4cc33e : q11EdgeS001G022082P04AtanH1 = N3.frac (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanH1_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 1 5 = q11EdgeS001G022082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH1 = N3.frac (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_801f723adf4cc33e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P04AtanH2 = N3.frac (12329104105499383009236047799192125035237963259267960433409173637440878287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad78c77b8536f23b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-5331296356189388993529 : Int) * (12329104105499383009236047799192125035237963259267960433409173637440878287 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-65730107792728496815043245957724494348135257176723602206871147578059777598353150062016719604823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH2) = N3.frac (-65730107792728496815043245957724494348135257176723602206871147578059777598353150062016719604823) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-65730107792728496815043245957724494348135257176723602206871147578059777598353150062016719604823 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH2)) = N3.frac (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH2)) = q11EdgeS001G022082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P04AtanDown ^ 2) 1 4 q11EdgeS001G022082P04AtanH2 q11EdgeS001G022082P04AtanH1 q11EdgeS001G022082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1834f7b7247e4b57 : q11EdgeS001G022082P04AtanH0 = N3.frac (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanH0_exact : hsum (-q11EdgeS001G022082P04AtanDown ^ 2) 0 6 = q11EdgeS001G022082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge8 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (-5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P04AtanH0 = N3.frac (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1834f7b7247e4b57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P04AtanH1 = N3.frac (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_801f723adf4cc33e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-5331296356189388993529 : Int) * (74562355933853667393380629978061150528050252510952676141525842831043511069527359800617622883965691 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-132504672166350107852343259363006551394570251215281685535849499516121221592843882168532592148345374989298912190219004513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH1) = N3.frac (-132504672166350107852343259363006551394570251215281685535849499516121221592843882168532592148345374989298912190219004513) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-132504672166350107852343259363006551394570251215281685535849499516121221592843882168532592148345374989298912190219004513 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH1)) = N3.frac (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P04AtanDown ^ 2)) * q11EdgeS001G022082P04AtanH1)) = q11EdgeS001G022082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P04AtanDown ^ 2) 0 5 q11EdgeS001G022082P04AtanH1 q11EdgeS001G022082P04AtanH0 q11EdgeS001G022082P04AtanH1_exact hBridge33
theorem q11EdgeS001G022082P04AtanP0_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c15a52973a9bb38 : q11EdgeS001G022082P04AtanP1 = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanP1_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP1 = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c15a52973a9bb38
  have hBridge2 : q11EdgeS001G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge10 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5331296356189388993529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04AtanP0 * (q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5331296356189388993529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5331296356189388993529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P04AtanP0 * (q11EdgeS001G022082P04AtanDown ^ 2)) = q11EdgeS001G022082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04AtanDown ^ 2) 0 q11EdgeS001G022082P04AtanP0 q11EdgeS001G022082P04AtanP1 q11EdgeS001G022082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa1efcb284153361 : q11EdgeS001G022082P04AtanP2 = N3.frac (28422720837518256438171198751517927603873841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanP2_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP2 = N3.frac (28422720837518256438171198751517927603873841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa1efcb284153361
  have hBridge2 : q11EdgeS001G022082P04AtanP1 = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c15a52973a9bb38
  have hBridge3 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge10 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5331296356189388993529 : Int) * (5331296356189388993529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28422720837518256438171198751517927603873841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04AtanP1 * (q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (28422720837518256438171198751517927603873841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28422720837518256438171198751517927603873841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28422720837518256438171198751517927603873841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P04AtanP1 * (q11EdgeS001G022082P04AtanDown ^ 2)) = q11EdgeS001G022082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04AtanDown ^ 2) 1 q11EdgeS001G022082P04AtanP1 q11EdgeS001G022082P04AtanP2 q11EdgeS001G022082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d26c92dac77742d : q11EdgeS001G022082P04AtanP3 = N3.frac (151529948034049299125068969737107444652149821676920949348481374889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanP3_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP3 = N3.frac (151529948034049299125068969737107444652149821676920949348481374889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d26c92dac77742d
  have hBridge2 : q11EdgeS001G022082P04AtanP2 = N3.frac (28422720837518256438171198751517927603873841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa1efcb284153361
  have hBridge3 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge10 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28422720837518256438171198751517927603873841 : Int) * (5331296356189388993529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (151529948034049299125068969737107444652149821676920949348481374889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04AtanP2 * (q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (151529948034049299125068969737107444652149821676920949348481374889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151529948034049299125068969737107444652149821676920949348481374889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (151529948034049299125068969737107444652149821676920949348481374889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P04AtanP2 * (q11EdgeS001G022082P04AtanDown ^ 2)) = q11EdgeS001G022082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04AtanDown ^ 2) 2 q11EdgeS001G022082P04AtanP2 q11EdgeS001G022082P04AtanP3 q11EdgeS001G022082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b4a49379e0046d3f : q11EdgeS001G022082P04AtanP4 = N3.frac (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanP4_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP4 = N3.frac (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b4a49379e0046d3f
  have hBridge2 : q11EdgeS001G022082P04AtanP3 = N3.frac (151529948034049299125068969737107444652149821676920949348481374889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d26c92dac77742d
  have hBridge3 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge10 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151529948034049299125068969737107444652149821676920949348481374889 : Int) * (5331296356189388993529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04AtanP3 * (q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P04AtanP3 * (q11EdgeS001G022082P04AtanDown ^ 2)) = q11EdgeS001G022082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04AtanDown ^ 2) 3 q11EdgeS001G022082P04AtanP3 q11EdgeS001G022082P04AtanP4 q11EdgeS001G022082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_adf56a795b651791 : q11EdgeS001G022082P04AtanP5 = N3.frac (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanP5_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP5 = N3.frac (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adf56a795b651791
  have hBridge2 : q11EdgeS001G022082P04AtanP4 = N3.frac (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b4a49379e0046d3f
  have hBridge3 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge10 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (807851059807494496697504455591779870125697770538622194795128213684399680358829844093281 : Int) * (5331296356189388993529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04AtanP4 * (q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P04AtanP4 * (q11EdgeS001G022082P04AtanDown ^ 2)) = q11EdgeS001G022082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04AtanDown ^ 2) 4 q11EdgeS001G022082P04AtanP4 q11EdgeS001G022082P04AtanP5 q11EdgeS001G022082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ad607b902a937e7 : q11EdgeS001G022082P04AtanP6 = N3.frac (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanP6_exact : (q11EdgeS001G022082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P04AtanP6 = N3.frac (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ad607b902a937e7
  have hBridge2 : q11EdgeS001G022082P04AtanP5 = N3.frac (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adf56a795b651791
  have hBridge3 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73015726773 : Int) * (73015726773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5331296356189388993529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P04AtanDown ^ 2) = (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanDown) := pow_two q11EdgeS001G022082P04AtanDown
  have hBridge10 : (q11EdgeS001G022082P04AtanDown ^ 2) = N3.frac (5331296356189388993529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4306893411495431570871736905610966628365806051718708899853138057863059664686794420550285213125030474181378649 : Int) * (5331296356189388993529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P04AtanP5 * (q11EdgeS001G022082P04AtanDown ^ 2)) = N3.frac (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P04AtanP5 * (q11EdgeS001G022082P04AtanDown ^ 2)) = q11EdgeS001G022082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P04AtanDown ^ 2) 5 q11EdgeS001G022082P04AtanP5 q11EdgeS001G022082P04AtanP6 q11EdgeS001G022082P04AtanP5_exact hBridge19
def q11EdgeS001G022082P04AtanSeries : QI := ⟨((103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Rat) / (455 * 2 ^ 520)), ((103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G022082P04AtanShifted : QI := ⟨((103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Rat) / (455 * 2 ^ 520)), ((103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G022082P04AtanPositive : QI := ⟨((44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493 : Rat) / (8678436279296875 * 2 ^ 520)), ((44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G022082P04AtanValue : QI := ⟨((1654200148079 : Rat) / 1099511627776), ((1654200148081 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fe115f491910054a : q11EdgeS001G022082P04AtanSeries.lo = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b891abd06e74b3a : q11EdgeS001G022082P04AtanSeries.hi = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanSeries_exact : atser q11EdgeS001G022082P04AtanRatio = q11EdgeS001G022082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P04AtanRatio q11EdgeS001G022082P04AtanDown q11EdgeS001G022082P04AtanUp q11EdgeS001G022082P04AtanH0 q11EdgeS001G022082P04AtanP6 q11EdgeS001G022082P04AtanSeries
    q11EdgeS001G022082P04AtanDown_exact q11EdgeS001G022082P04AtanUp_exact q11EdgeS001G022082P04AtanH0_exact q11EdgeS001G022082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04AtanDown = N3.frac (73015726773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P04AtanUp = N3.frac (36507863387) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082P04AtanH0 = N3.frac (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1834f7b7247e4b57
  have hBridge7 : q11EdgeS001G022082P04AtanP6 = N3.frac (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ad607b902a937e7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73015726773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73015726773 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (73015726773 : Int) * (90246241060875450530104827760742409050145132497807541263537227979406545548996597929869054772656478725267312106855943263647 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (6589394879591175556089412114826593154839199450455798454437357425658159200493314878753856318948057081992405392182308533409639255521131 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanH0) = N3.frac (6589394879591175556089412114826593154839199450455798454437357425658159200493314878753856318948057081992405392182308533409639255521131) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73015726773 : Int) * (22961325151201681052875647732263352025149973881101706884985627462212767810046259610004375289819509610239776856812567966527759762321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) = N3.frac (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) / (13 : Rat)) = N3.frac (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((6589394879591175556089412114826593154839199450455798454437357425658159200493314878753856318948057081992405392182308533409639255521131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanH0) - ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) / (13 : Rat))) = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((6589394879591175556089412114826593154839199450455798454437357425658159200493314878753856318948057081992405392182308533409639255521131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1676537843586154856375059260764337968349466717250608618138043510812892836410427256174705003496014002186115269993515206316483116325413556320133 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (103559164872464692881491714938147620733213140184839552753086280304348403525142184542297038936491312580490472757593224807094584646134732006589998650249365870383 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanH0) + ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) / (13 : Rat))) = N3.frac (103559164872464692881491714938147620733213140184839552753086280304348403525142184542297038936491312580490472757593224807094584646134732006589998650249365870383) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36507863387 : Int) * 1099511627776 - (73015726773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G022082P04AtanUp - q11EdgeS001G022082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((103559164872464692881491714938147620733213140184839552753086280304348403525142184542297038936491312580490472757593224807094584646134732006589998650249365870383 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanH0) + ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P04AtanUp - q11EdgeS001G022082P04AtanDown)) = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P04AtanSeries.lo = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe115f491910054a
  have hBridge52 : q11EdgeS001G022082P04AtanSeries.hi = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b891abd06e74b3a
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanH0) - ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) / (13 : Rat))) = q11EdgeS001G022082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanH0) + ((q11EdgeS001G022082P04AtanDown * q11EdgeS001G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P04AtanUp - q11EdgeS001G022082P04AtanDown)) = q11EdgeS001G022082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_680489e22caa9239 : q11EdgeS001G022082P04AtanShifted.lo = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60e536eebffb7cf0 : q11EdgeS001G022082P04AtanShifted.hi = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanShifted_exact : atanS q11EdgeS001G022082P04AtanReduced = q11EdgeS001G022082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P04AtanReduced q11EdgeS001G022082P04AtanRatio q11EdgeS001G022082P04AtanIndex q11EdgeS001G022082P04AtanSeries q11EdgeS001G022082P04AtanShifted
    q11EdgeS001G022082P04AtanIndex_exact q11EdgeS001G022082P04AtanRatio_exact q11EdgeS001G022082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04AtanSeries.lo = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe115f491910054a
  have hBridge5 : q11EdgeS001G022082P04AtanSeries.hi = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b891abd06e74b3a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P04AtanSeries.lo) = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P04AtanSeries.hi) = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P04AtanShifted.lo = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680489e22caa9239
  have hBridge17 : q11EdgeS001G022082P04AtanShifted.hi = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60e536eebffb7cf0
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P04AtanSeries.lo) = q11EdgeS001G022082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P04AtanSeries.hi) = q11EdgeS001G022082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_807e642c3d6ec6f0 : q11EdgeS001G022082P04AtanPositive.lo = N3.frac (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17d0c6358b656ed5 : q11EdgeS001G022082P04AtanPositive.hi = N3.frac (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P04AtanPositive_exact : atanP q11EdgeS001G022082P04AtanMagnitude = q11EdgeS001G022082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P04AtanMagnitude q11EdgeS001G022082P04AtanReduced q11EdgeS001G022082P04AtanShifted q11EdgeS001G022082P04AtanPositive
    q11EdgeS001G022082P04AtanReduced_exact q11EdgeS001G022082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04AtanMagnitude = N3.frac (516977567358796050931) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (516977567358796050931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482646422646296050930 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P04AtanShifted.lo = N3.frac (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680489e22caa9239
  have hBridge24 : q11EdgeS001G022082P04AtanShifted.hi = N3.frac (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60e536eebffb7cf0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (103559164873885088471885491403426247472769030853955164907998842177989319941771728683460032293646051857384361604470946060754824659552160835524074820063727900463 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P04AtanShifted.hi) = N3.frac (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (103559164872464575523842663907307674479064886681181768290416072761745133862096427639798490206583380351140228036613071779025685100070289852771855871300423461073 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P04AtanShifted.lo) = N3.frac (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P04AtanPositive.lo = N3.frac (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_807e642c3d6ec6f0
  have hBridge46 : q11EdgeS001G022082P04AtanPositive.hi = N3.frac (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17d0c6358b656ed5
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P04AtanShifted.hi) = q11EdgeS001G022082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P04AtanShifted.lo) = q11EdgeS001G022082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P04AtanValue_exact : atanI q11EdgeS001G022082P04AtanArgument = q11EdgeS001G022082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P04AtanArgument q11EdgeS001G022082P04AtanMagnitude q11EdgeS001G022082P04AtanPositive q11EdgeS001G022082P04AtanValue
    q11EdgeS001G022082P04AtanMagnitude_exact q11EdgeS001G022082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04AtanArgument = N3.frac (516977567358796050931) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (516977567358796050931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516977567358796050931 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P04AtanPositive.lo = N3.frac (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_807e642c3d6ec6f0
  have hBridge10 : q11EdgeS001G022082P04AtanPositive.hi = N3.frac (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17d0c6358b656ed5
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1654200148079 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11247155417263828346418592020121258454945438889743844307449572616757890008901467191928921689497418412697379026938031631731300154021140681805749954217166102627401502522605568 rfl
  have hInt13 : (44815418166364287661488213562317411253944211125320526450137033758088260106641283143398915436307851552644187194387382816204548355449980243339752243673184399567450211636812493 : Int) * 1099511627776 < ((1654200148079 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18540699114591062670701434221009893830226003729248045276848378832916927538381071257508836150668309417375689798622765014452576880546416394979539646846155497372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P04AtanPositive.lo) = N3.frac (1654200148079) 1099511627776 := root129_rdn_cert (1654200148079 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1654200148081 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11249616749308517142071490022220041451744478567178330297494659865582744647858719788609879075573743557808705058402640987072830654146179217809067178589927255210893466849509375 rfl
  have hInt17 : (44815418166391381795930572243700871137529112102106729479812074042629527425039978197042811490731708388305761465763234997410599497449981777968991234649765632052778942356972851 : Int) * 1099511627776 ≤ (1654200148081 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18538237782546373875048536218911110833426964051813559286803291584092072899423818660827878764591984272264363767158155659111046380421377858976222422473394344789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G022082P04AtanPositive.hi) = N3.frac (1654200148081) 1099511627776 := root129_rup_cert (1654200148081 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P04AtanValue.lo = N3.frac (1654200148079) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082P04AtanValue.hi = N3.frac (1654200148081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654200148079 : Int) * 1099511627776 = (1654200148079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P04AtanPositive.lo) = q11EdgeS001G022082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654200148081 : Int) * 1099511627776 = (1654200148081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P04AtanPositive.hi) = q11EdgeS001G022082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P04 : EV := ⟨⟨((-720093572173 : Rat) / 1099511627776), ((-180023392707 : Rat) / 274877906944)⟩, ⟨((553380147157 : Rat) / 1099511627776), ((553380147971 : Rat) / 1099511627776)⟩, ⟨((1654200148079 : Rat) / 1099511627776), ((1654200148081 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082P04AtU_exact : edge q11EdgeS001G022082P04U q11EdgeS001G022082Y = q11EdgeS001G022082P04 := by
  refine q11Edge082_exact q11EdgeS001G022082P04U q11EdgeS001G022082Y q11EdgeS001G022082P04LogArgument q11EdgeS001G022082P04AtanArgument q11EdgeS001G022082P04LogValue q11EdgeS001G022082P04AtanValue q11EdgeS001G022082P04
    q11EdgeS001G022082P04LogArgument_exact q11EdgeS001G022082P04AtanArgument_exact q11EdgeS001G022082P04LogValue_exact q11EdgeS001G022082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P04U = N3.frac (516977567358796050931) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (516977567358796050931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516977567358796050931 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P04LogValue.lo = N3.frac (553380147157) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G022082P04LogValue.hi = N3.frac (553380147971) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (553380147157 : Int) * (1099511627776 : Int) = (553380147157 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) = N3.frac (553380147157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (553380147971 : Int) * (1099511627776 : Int) = (553380147971 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) = N3.frac (553380147971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P04AtanValue.lo = N3.frac (1654200148079) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082P04AtanValue.hi = N3.frac (1654200148081) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((553380147157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546131480619 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) - (1 : Rat)) = N3.frac (-546131480619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (516977567358796050931 : Int) * (-546131480619 : Int) * (344388163192558841378866462720000 : Int) = (-282337724308468092508197163406289 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) - (1 : Rat))) = N3.frac (-282337724308468092508197163406289) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1654200148079 : Int) * (2152426019953492758617915392 : Int) = (354941154169619236764296875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.lo) = N3.frac (354941154169619236764296875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-282337724308468092508197163406289 : Int) * 2152426019953492758617915392 + (354941154169619236764296875 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-225547139641329014625909663406289 : Int) * 344388163192558841378866462720000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.lo)) = N3.frac (-225547139641329014625909663406289) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((553380147971 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546131479805 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) - (1 : Rat)) = N3.frac (-546131479805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68877632638511768275773292544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (516977567358796050931 : Int) * (-546131479805 : Int) * (68877632638511768275773292544000 : Int) = (-56467544777529670535627435589691 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) - (1 : Rat))) = N3.frac (-56467544777529670535627435589691) (68877632638511768275773292544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1654200148081 : Int) * (2152426019953492758617915392 : Int) = (354941154170048376073203125 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.hi) = N3.frac (354941154170048376073203125) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68877632638511768275773292544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68877632638511768275773292544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-56467544777529670535627435589691 : Int) * 2152426019953492758617915392 + (354941154170048376073203125 : Int) * 68877632638511768275773292544000) * (68877632638511768275773292544000 : Int) = (-45109427844088122501284935589691 : Int) * 68877632638511768275773292544000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.hi)) = N3.frac (-45109427844088122501284935589691) (68877632638511768275773292544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-720093572173 : Int) * 344388163192558841378866462720000 ≤ (-225547139641329014625909663406289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169330465689990293016454665076736 rfl
  have hInt80 : (-225547139641329014625909663406289 : Int) * 1099511627776 < ((-720093572173 : Int)+1) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057697502568548362411797643263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.lo))) = N3.frac (-720093572173) 1099511627776 := root129_rdn_cert (-720093572173 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68877632638511768275773292544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-720093570828 : Int)-1) * 68877632638511768275773292544000 < (-45109427844088122501284935589691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16666252265098457470935744118783 rfl
  have hInt84 : (-45109427844088122501284935589691 : Int) * 1099511627776 ≤ (-720093570828 : Int) * 68877632638511768275773292544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52211380373413310804837548425216 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.hi))) = N3.frac (-720093570828) 1099511627776 := root129_rup_cert (-720093570828 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P04.g.lo = N3.frac (-720093572173) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-720093572173 : Int) * 1099511627776 = (-720093572173 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.lo))) = q11EdgeS001G022082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P04.g.hi = N3.frac (-180023392707) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-720093570828 : Int) * 274877906944 = (-180023392707 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P04AtanValue.hi))) = q11EdgeS001G022082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P04.l.lo = N3.frac (553380147157) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553380147157 : Int) * 1099511627776 = (553380147157 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.lo) = q11EdgeS001G022082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P04.l.hi = N3.frac (553380147971) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (553380147971 : Int) * 1099511627776 = (553380147971 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P04LogValue.hi) = q11EdgeS001G022082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P04.a.lo = N3.frac (1654200148079) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654200148079 : Int) * 1099511627776 = (1654200148079 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082P04AtanValue.lo = q11EdgeS001G022082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P04.a.hi = N3.frac (1654200148081) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654200148081 : Int) * 1099511627776 = (1654200148081 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082P04AtanValue.hi = q11EdgeS001G022082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P04_exact : edge (q11EdgeS001G022082X - pinnedEdge 4) q11EdgeS001G022082Y = q11EdgeS001G022082P04 := by
  rw [q11EdgeS001G022082P04U_exact]
  exact q11EdgeS001G022082P04AtU_exact

end Li2Lean.P0.Q11Data
end
