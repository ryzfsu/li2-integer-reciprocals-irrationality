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
def q11EdgeS001G022082F00U : Rat := ((908501579579974607181 : Rat) / 313219209776942845000)
def q11EdgeS001G022082F00LogArgument : Rat := ((826553747596579550851713272572755256766761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082F00AtanArgument : Rat := ((908501579579974607181 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082F00U_exact : q11EdgeS001G022082X + frequencyEdge 0 = q11EdgeS001G022082F00U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 2 + (1 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (908501579579974607181 : Int) * 313219209776942845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G022082X + frequencyEdge 0) = N3.frac (908501579579974607181) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082F00U = N3.frac (908501579579974607181) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908501579579974607181 : Int) * 313219209776942845000 = (908501579579974607181 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X + frequencyEdge 0) = q11EdgeS001G022082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082F00LogArgument_exact : q11EdgeS001G022082F00U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082F00LogArgument := by
  have hBridge1 : q11EdgeS001G022082F00U = N3.frac (908501579579974607181) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908501579579974607181 : Int) * (908501579579974607181 : Int) * (98106273373292528301859394396694025000000 : Int) = (825375120099308934144057022572755256766761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082F00U * q11EdgeS001G022082F00U) = N3.frac (825375120099308934144057022572755256766761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00U ^ 2) = (q11EdgeS001G022082F00U * q11EdgeS001G022082F00U) := pow_two q11EdgeS001G022082F00U
  have hBridge8 : (q11EdgeS001G022082F00U ^ 2) = N3.frac (825375120099308934144057022572755256766761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((825375120099308934144057022572755256766761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (826553747596579550851713272572755256766761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082F00U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (826553747596579550851713272572755256766761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082F00LogArgument = N3.frac (826553747596579550851713272572755256766761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826553747596579550851713272572755256766761 : Int) * 98106273373292528301859394396694025000000 = (826553747596579550851713272572755256766761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082F00U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082F00AtanArgument_exact : q11EdgeS001G022082F00U / q11EdgeS001G022082Y = q11EdgeS001G022082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G022082F00U = N3.frac (908501579579974607181) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908501579579974607181 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (908501579579974607181 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082F00U / q11EdgeS001G022082Y) = N3.frac (908501579579974607181) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082F00AtanArgument = N3.frac (908501579579974607181) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908501579579974607181 : Int) * 34331144712500000000 = (908501579579974607181 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082F00U / q11EdgeS001G022082Y) = q11EdgeS001G022082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082F00LogK : Int := 3
def q11EdgeS001G022082F00LogDown : Rat := ((578967471457 : Rat) / 549755813888)
def q11EdgeS001G022082F00LogUp : Rat := ((1157934942915 : Rat) / 1099511627776)
def q11EdgeS001G022082F00LogY : Rat := ((29211657569 : Rat) / 1128723285345)
theorem q11EdgeS001G022082F00LogK_exact : logRed q11EdgeS001G022082F00LogArgument = q11EdgeS001G022082F00LogK := by
  have hBridge1 : q11EdgeS001G022082F00LogArgument = N3.frac (826553747596579550851713272572755256766761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3993797875430293260891698786916779514841 : Int) * 826553747596579550851713272572755256766761 + (-33648088828321774322889917662947311227275 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082F00LogArgument.num = (826553747596579550851713272572755256766761 : Int) ∧ q11EdgeS001G022082F00LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (3993797875430293260891698786916779514841) (-33648088828321774322889917662947311227275) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 826553747596579550851713272572755256766761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (826553747596579550851713272572755256766761 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 826553747596579550851713272572755256766761 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (784850186986340226414875155173552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826553747596579550851713272572755256766761 : Int) * 1 * (784850186986340226414875155173552200000000 : Int) = (826553747596579550851713272572755256766761 : Int) * 98106273373292528301859394396694025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082F00LogArgument / pow2z (3 : Int)) = N3.frac (826553747596579550851713272572755256766761) (784850186986340226414875155173552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (784850186986340226414875155173552200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784850186986340226414875155173552199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (826553747596579550851713272572755256766761 : Int) * 3 ≤ (4 : Int) * 784850186986340226414875155173552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659739505155622253104360802975943029699717 rfl
  have hBridge42 : (q11EdgeS001G022082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (784850186986340226414875155173552200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784850186986340226414875155173552199999999 rfl
  have hInt45 : (2 : Int) * 784850186986340226414875155173552200000000 ≤ (826553747596579550851713272572755256766761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909960868817058199725389507371161370300283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G022082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G022082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 826553747596579550851713272572755256766761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G022082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G022082F00LogDown_exact : rdn (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK) = q11EdgeS001G022082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogArgument = N3.frac (826553747596579550851713272572755256766761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784850186986340226414875155173552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826553747596579550851713272572755256766761 : Int) * 1 * (784850186986340226414875155173552200000000 : Int) = (826553747596579550851713272572755256766761 : Int) * 98106273373292528301859394396694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK) = N3.frac (826553747596579550851713272572755256766761) (784850186986340226414875155173552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784850186986340226414875155173552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157934942914 : Int) * 784850186986340226414875155173552200000000 ≤ (826553747596579550851713272572755256766761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198133955351929838570049287283115081153536 rfl
  have hInt18 : (826553747596579550851713272572755256766761 : Int) * 1099511627776 < ((1157934942914 : Int)+1) * 784850186986340226414875155173552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586716231634410387844825867890437118846463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK)) = N3.frac (1157934942914) 1099511627776 := root129_rdn_cert (1157934942914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F00LogDown = N3.frac (578967471457) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157934942914 : Int) * 549755813888 = (578967471457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK)) = q11EdgeS001G022082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F00LogUp_exact : rup (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK) = q11EdgeS001G022082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogArgument = N3.frac (826553747596579550851713272572755256766761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784850186986340226414875155173552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826553747596579550851713272572755256766761 : Int) * 1 * (784850186986340226414875155173552200000000 : Int) = (826553747596579550851713272572755256766761 : Int) * 98106273373292528301859394396694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK) = N3.frac (826553747596579550851713272572755256766761) (784850186986340226414875155173552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784850186986340226414875155173552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157934942915 : Int)-1) * 784850186986340226414875155173552200000000 < (826553747596579550851713272572755256766761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198133955351929838570049287283115081153535 rfl
  have hInt18 : (826553747596579550851713272572755256766761 : Int) * 1099511627776 ≤ (1157934942915 : Int) * 784850186986340226414875155173552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586716231634410387844825867890437118846464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK)) = N3.frac (1157934942915) 1099511627776 := root129_rup_cert (1157934942915 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082F00LogUp = N3.frac (1157934942915) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157934942915 : Int) * 1099511627776 = (1157934942915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082F00LogArgument / pow2z q11EdgeS001G022082F00LogK)) = q11EdgeS001G022082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082F00LogY_exact : logCoordinate q11EdgeS001G022082F00LogDown = q11EdgeS001G022082F00LogY := by
  have hBridge1 : q11EdgeS001G022082F00LogDown = N3.frac (578967471457) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((578967471457 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29211657569 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082F00LogDown - (1 : Rat)) = N3.frac (29211657569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((578967471457 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1128723285345 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082F00LogDown + (1 : Rat)) = N3.frac (1128723285345) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29211657569 : Int) * 549755813888 * (1128723285345 : Int) = (29211657569 : Int) * 549755813888 * (1128723285345 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082F00LogDown - (1 : Rat)) / (q11EdgeS001G022082F00LogDown + (1 : Rat))) = N3.frac (29211657569) (1128723285345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082F00LogDown = ((q11EdgeS001G022082F00LogDown - (1 : Rat)) / (q11EdgeS001G022082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082F00LogDown = N3.frac (29211657569) (1128723285345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt23 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29211657569 : Int) * 1128723285345 = (29211657569 : Int) * 1128723285345 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082F00LogDown = q11EdgeS001G022082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082F00LogH0 : Rat := ((86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644 : Rat) / 86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375)
def q11EdgeS001G022082F00LogH1 : Rat := ((22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229 : Rat) / 67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375)
def q11EdgeS001G022082F00LogH2 : Rat := ((10620188059145841992778016057349315695929335991955212253791975670144130464 : Rat) / 53075534658986331398316360967582157189198758834962115537068287775641859375)
def q11EdgeS001G022082F00LogH3 : Rat := ((5954532606349069731929144857194794386872655212349 : Rat) / 41660013720927841921129105121158682414708035899375)
def q11EdgeS001G022082F00LogH4 : Rat := ((519328099708202586828412 : Rat) / 4671392934560037736486425)
def q11EdgeS001G022082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F00LogP1 : Rat := ((853320937928514989761 : Rat) / 1274016254880010291769025)
def q11EdgeS001G022082F00LogP2 : Rat := ((728156623107200532024943938324869934837121 : Rat) / 1623117417698487347576458641084104509663949450625)
def q11EdgeS001G022082F00LogP3 : Rat := ((621351292588696548883210306822362796688656657139323142517718081 : Rat) / 2067877973726740184349988089646058072306445149414108397548115108141890625)
def q11EdgeS001G022082F00LogP4 : Rat := ((530212067774881683777665013856346168248280856554610324227566847206071244740799568641 : Rat) / 2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625)
def q11EdgeS001G022082F00LogP5 : Rat := ((452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801 : Rat) / 3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625)
def q11EdgeS001G022082F00LogP6 : Rat := ((386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561 : Rat) / 4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625)
theorem q11EdgeS001G022082F00LogH6_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 6 0 = q11EdgeS001G022082F00LogH6 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082F00LogH5_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 5 1 = q11EdgeS001G022082F00LogH5 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (853320937928514989761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1274016254880010291769025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH6)) = q11EdgeS001G022082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 5 0 q11EdgeS001G022082F00LogH6 q11EdgeS001G022082F00LogH5 q11EdgeS001G022082F00LogH6_exact hBridge32
theorem q11EdgeS001G022082F00LogH4_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 4 2 = q11EdgeS001G022082F00LogH4 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH4 = N3.frac (519328099708202586828412) (4671392934560037736486425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14014178803680113209459275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (853320937928514989761 : Int) * (1 : Int) * (14014178803680113209459275 : Int) = (853320937928514989761 : Int) * 1274016254880010291769025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH5) = N3.frac (853320937928514989761) (14014178803680113209459275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14014178803680113209459275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4671392934560037736486425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14014178803680113209459275 + (853320937928514989761 : Int) * 9) * (4671392934560037736486425 : Int) = (519328099708202586828412 : Int) * 9 * 14014178803680113209459275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH5)) = N3.frac (519328099708202586828412) (4671392934560037736486425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4671392934560037736486425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4671392934560037736486425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (519328099708202586828412 : Int) * 4671392934560037736486425 = (519328099708202586828412 : Int) * 4671392934560037736486425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH5)) = q11EdgeS001G022082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 4 1 q11EdgeS001G022082F00LogH5 q11EdgeS001G022082F00LogH4 q11EdgeS001G022082F00LogH5_exact hBridge32
theorem q11EdgeS001G022082F00LogH3_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 3 3 = q11EdgeS001G022082F00LogH3 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH3 = N3.frac (5954532606349069731929144857194794386872655212349) (41660013720927841921129105121158682414708035899375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F00LogH4 = N3.frac (519328099708202586828412) (4671392934560037736486425) := rfl
  have hInt19 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4671392934560037736486425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5951430531561120274447015017308383202101147985625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (853320937928514989761 : Int) * (519328099708202586828412 : Int) * (5951430531561120274447015017308383202101147985625 : Int) = (443153541135636783161405698058740681643889532 : Int) * 1274016254880010291769025 * 4671392934560037736486425 := rfl
  have hBridge23 : ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH4) = N3.frac (443153541135636783161405698058740681643889532) (5951430531561120274447015017308383202101147985625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5951430531561120274447015017308383202101147985625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41660013720927841921129105121158682414708035899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5951430531561120274447015017308383202101147985625 + (443153541135636783161405698058740681643889532 : Int) * 7) * (41660013720927841921129105121158682414708035899375 : Int) = (5954532606349069731929144857194794386872655212349 : Int) * 7 * 5951430531561120274447015017308383202101147985625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH4)) = N3.frac (5954532606349069731929144857194794386872655212349) (41660013720927841921129105121158682414708035899375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41660013720927841921129105121158682414708035899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41660013720927841921129105121158682414708035899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5954532606349069731929144857194794386872655212349 : Int) * 41660013720927841921129105121158682414708035899375 = (5954532606349069731929144857194794386872655212349 : Int) * 41660013720927841921129105121158682414708035899375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH4)) = q11EdgeS001G022082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 3 2 q11EdgeS001G022082F00LogH4 q11EdgeS001G022082F00LogH3 q11EdgeS001G022082F00LogH4_exact hBridge32
theorem q11EdgeS001G022082F00LogH2_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 2 4 = q11EdgeS001G022082F00LogH2 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH2 = N3.frac (10620188059145841992778016057349315695929335991955212253791975670144130464) (53075534658986331398316360967582157189198758834962115537068287775641859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F00LogH3 = N3.frac (5954532606349069731929144857194794386872655212349) (41660013720927841921129105121158682414708035899375) := rfl
  have hInt19 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41660013720927841921129105121158682414708035899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (853320937928514989761 : Int) * (5954532606349069731929144857194794386872655212349 : Int) * (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) = (5081127348575713114743863832884258089584224962789146378318115015758589 : Int) * 1274016254880010291769025 * 41660013720927841921129105121158682414708035899375 := rfl
  have hBridge23 : ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH3) = N3.frac (5081127348575713114743863832884258089584224962789146378318115015758589) (53075534658986331398316360967582157189198758834962115537068287775641859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53075534658986331398316360967582157189198758834962115537068287775641859375 + (5081127348575713114743863832884258089584224962789146378318115015758589 : Int) * 5) * (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) = (10620188059145841992778016057349315695929335991955212253791975670144130464 : Int) * 5 * 53075534658986331398316360967582157189198758834962115537068287775641859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH3)) = N3.frac (10620188059145841992778016057349315695929335991955212253791975670144130464) (53075534658986331398316360967582157189198758834962115537068287775641859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10620188059145841992778016057349315695929335991955212253791975670144130464 : Int) * 53075534658986331398316360967582157189198758834962115537068287775641859375 = (10620188059145841992778016057349315695929335991955212253791975670144130464 : Int) * 53075534658986331398316360967582157189198758834962115537068287775641859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH3)) = q11EdgeS001G022082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 2 3 q11EdgeS001G022082F00LogH3 q11EdgeS001G022082F00LogH2 q11EdgeS001G022082F00LogH3_exact hBridge32
theorem q11EdgeS001G022082F00LogH1_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 1 5 = q11EdgeS001G022082F00LogH1 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH1 = N3.frac (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229) (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F00LogH2 = N3.frac (10620188059145841992778016057349315695929335991955212253791975670144130464) (53075534658986331398316360967582157189198758834962115537068287775641859375) := rfl
  have hInt19 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53075534658986331398316360967582157189198758834962115537068287775641859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (853320937928514989761 : Int) * (10620188059145841992778016057349315695929335991955212253791975670144130464 : Int) * (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) = (9062428835607545115928979835388367221394821526649230180389473166128830355378563179175208179104 : Int) * 1274016254880010291769025 * 53075534658986331398316360967582157189198758834962115537068287775641859375 := rfl
  have hBridge23 : ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH2) = N3.frac (9062428835607545115928979835388367221394821526649230180389473166128830355378563179175208179104) (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 + (9062428835607545115928979835388367221394821526649230180389473166128830355378563179175208179104 : Int) * 3) * (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) = (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229 : Int) * 3 * 67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH2)) = N3.frac (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229) (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229 : Int) * 67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 = (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229 : Int) * 67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH2)) = q11EdgeS001G022082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 1 4 q11EdgeS001G022082F00LogH2 q11EdgeS001G022082F00LogH1 q11EdgeS001G022082F00LogH2_exact hBridge32
theorem q11EdgeS001G022082F00LogH0_exact : hsum (q11EdgeS001G022082F00LogY ^ 2) 0 6 = q11EdgeS001G022082F00LogH0 := by
  have hBridge1 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt2 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge6 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge8 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082F00LogH0 = N3.frac (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644) (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082F00LogH1 = N3.frac (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229) (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375) := rfl
  have hInt19 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (853320937928514989761 : Int) * (22548760392834257580561646448772927223273203888172398870203171444807815576935564108858444885132229 : Int) * (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) = (19241329367538678789619960149114870543407995080578831690591571963624554675099307611025759806037349061095507431066107269 : Int) * 1274016254880010291769025 * 67619093891995950106337152406812616568155427199937248920068345914925060239740556637037809030859375 := rfl
  have hBridge23 : ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH1) = N3.frac (19241329367538678789619960149114870543407995080578831690591571963624554675099307611025759806037349061095507431066107269) (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 + (19241329367538678789619960149114870543407995080578831690591571963624554675099307611025759806037349061095507431066107269 : Int) * 1) * (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) = (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644 : Int) * 1 * 86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH1)) = N3.frac (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644) (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644 : Int) * 86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 = (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644 : Int) * 86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082F00LogY ^ 2) * q11EdgeS001G022082F00LogH1)) = q11EdgeS001G022082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 0 5 q11EdgeS001G022082F00LogH1 q11EdgeS001G022082F00LogH0 q11EdgeS001G022082F00LogH1_exact hBridge32
theorem q11EdgeS001G022082F00LogP0_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F00LogP0 := by
  have hBridge1 : q11EdgeS001G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082F00LogP1_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F00LogP1 := by
  have hBridge1 : q11EdgeS001G022082F00LogP1 = N3.frac (853320937928514989761) (1274016254880010291769025) := rfl
  have hBridge2 : q11EdgeS001G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt4 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge8 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge10 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (853320937928514989761 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1 * 1274016254880010291769025 := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogP0 * (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (853320937928514989761 : Int) * 1274016254880010291769025 = (853320937928514989761 : Int) * 1274016254880010291769025 := rfl
  have hBridge19 : (q11EdgeS001G022082F00LogP0 * (q11EdgeS001G022082F00LogY ^ 2)) = q11EdgeS001G022082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 0 q11EdgeS001G022082F00LogP0 q11EdgeS001G022082F00LogP1 q11EdgeS001G022082F00LogP0_exact hBridge19
theorem q11EdgeS001G022082F00LogP2_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F00LogP2 := by
  have hBridge1 : q11EdgeS001G022082F00LogP2 = N3.frac (728156623107200532024943938324869934837121) (1623117417698487347576458641084104509663949450625) := rfl
  have hBridge2 : q11EdgeS001G022082F00LogP1 = N3.frac (853320937928514989761) (1274016254880010291769025) := rfl
  have hBridge3 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt4 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge8 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge10 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge9.trans hBridge8
  have hInt11 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1623117417698487347576458641084104509663949450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853320937928514989761 : Int) * (853320937928514989761 : Int) * (1623117417698487347576458641084104509663949450625 : Int) = (728156623107200532024943938324869934837121 : Int) * 1274016254880010291769025 * 1274016254880010291769025 := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogP1 * (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (728156623107200532024943938324869934837121) (1623117417698487347576458641084104509663949450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1623117417698487347576458641084104509663949450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1623117417698487347576458641084104509663949450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (728156623107200532024943938324869934837121 : Int) * 1623117417698487347576458641084104509663949450625 = (728156623107200532024943938324869934837121 : Int) * 1623117417698487347576458641084104509663949450625 := rfl
  have hBridge19 : (q11EdgeS001G022082F00LogP1 * (q11EdgeS001G022082F00LogY ^ 2)) = q11EdgeS001G022082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 1 q11EdgeS001G022082F00LogP1 q11EdgeS001G022082F00LogP2 q11EdgeS001G022082F00LogP1_exact hBridge19
theorem q11EdgeS001G022082F00LogP3_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F00LogP3 := by
  have hBridge1 : q11EdgeS001G022082F00LogP3 = N3.frac (621351292588696548883210306822362796688656657139323142517718081) (2067877973726740184349988089646058072306445149414108397548115108141890625) := rfl
  have hBridge2 : q11EdgeS001G022082F00LogP2 = N3.frac (728156623107200532024943938324869934837121) (1623117417698487347576458641084104509663949450625) := rfl
  have hBridge3 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt4 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge8 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge10 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge9.trans hBridge8
  have hInt11 : (1623117417698487347576458641084104509663949450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2067877973726740184349988089646058072306445149414108397548115108141890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (728156623107200532024943938324869934837121 : Int) * (853320937928514989761 : Int) * (2067877973726740184349988089646058072306445149414108397548115108141890625 : Int) = (621351292588696548883210306822362796688656657139323142517718081 : Int) * 1623117417698487347576458641084104509663949450625 * 1274016254880010291769025 := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogP2 * (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (621351292588696548883210306822362796688656657139323142517718081) (2067877973726740184349988089646058072306445149414108397548115108141890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2067877973726740184349988089646058072306445149414108397548115108141890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2067877973726740184349988089646058072306445149414108397548115108141890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (621351292588696548883210306822362796688656657139323142517718081 : Int) * 2067877973726740184349988089646058072306445149414108397548115108141890625 = (621351292588696548883210306822362796688656657139323142517718081 : Int) * 2067877973726740184349988089646058072306445149414108397548115108141890625 := rfl
  have hBridge19 : (q11EdgeS001G022082F00LogP2 * (q11EdgeS001G022082F00LogY ^ 2)) = q11EdgeS001G022082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 2 q11EdgeS001G022082F00LogP2 q11EdgeS001G022082F00LogP3 q11EdgeS001G022082F00LogP2_exact hBridge19
theorem q11EdgeS001G022082F00LogP4_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F00LogP4 := by
  have hBridge1 : q11EdgeS001G022082F00LogP4 = N3.frac (530212067774881683777665013856346168248280856554610324227566847206071244740799568641) (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625) := rfl
  have hBridge2 : q11EdgeS001G022082F00LogP3 = N3.frac (621351292588696548883210306822362796688656657139323142517718081) (2067877973726740184349988089646058072306445149414108397548115108141890625) := rfl
  have hBridge3 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt4 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge8 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge10 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge9.trans hBridge8
  have hInt11 : (2067877973726740184349988089646058072306445149414108397548115108141890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (621351292588696548883210306822362796688656657139323142517718081 : Int) * (853320937928514989761 : Int) * (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 : Int) = (530212067774881683777665013856346168248280856554610324227566847206071244740799568641 : Int) * 2067877973726740184349988089646058072306445149414108397548115108141890625 * 1274016254880010291769025 := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogP3 * (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (530212067774881683777665013856346168248280856554610324227566847206071244740799568641) (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (530212067774881683777665013856346168248280856554610324227566847206071244740799568641 : Int) * 2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 = (530212067774881683777665013856346168248280856554610324227566847206071244740799568641 : Int) * 2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 := rfl
  have hBridge19 : (q11EdgeS001G022082F00LogP3 * (q11EdgeS001G022082F00LogY ^ 2)) = q11EdgeS001G022082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 3 q11EdgeS001G022082F00LogP3 q11EdgeS001G022082F00LogP4 q11EdgeS001G022082F00LogP3_exact hBridge19
theorem q11EdgeS001G022082F00LogP5_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F00LogP5 := by
  have hBridge1 : q11EdgeS001G022082F00LogP5 = N3.frac (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801) (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625) := rfl
  have hBridge2 : q11EdgeS001G022082F00LogP4 = N3.frac (530212067774881683777665013856346168248280856554610324227566847206071244740799568641) (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625) := rfl
  have hBridge3 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt4 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge8 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge10 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge9.trans hBridge8
  have hInt11 : (2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (530212067774881683777665013856346168248280856554610324227566847206071244740799568641 : Int) * (853320937928514989761 : Int) * (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 : Int) = (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801 : Int) * 2634510151636205848298850093771920126032029631166386321561104386295781567782099609235239312890625 * 1274016254880010291769025 := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogP4 * (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801) (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801 : Int) * 3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 = (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801 : Int) * 3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 := rfl
  have hBridge19 : (q11EdgeS001G022082F00LogP4 * (q11EdgeS001G022082F00LogY ^ 2)) = q11EdgeS001G022082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 4 q11EdgeS001G022082F00LogP4 q11EdgeS001G022082F00LogP5 q11EdgeS001G022082F00LogP4_exact hBridge19
theorem q11EdgeS001G022082F00LogP6_exact : (q11EdgeS001G022082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F00LogP6 := by
  have hBridge1 : q11EdgeS001G022082F00LogP6 = N3.frac (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561) (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625) := rfl
  have hBridge2 : q11EdgeS001G022082F00LogP5 = N3.frac (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801) (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625) := rfl
  have hBridge3 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hInt4 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge8 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge10 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge9.trans hBridge8
  have hInt11 : (3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (452441058974679396146447713961820365827295854690266756369397458225524668018463703309473973192651331684801 : Int) * (853320937928514989761 : Int) * (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 : Int) = (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561 : Int) * 3356408756830926992832429073034256537828162185816755098077253525694657855192053082620218516080166361402398870017587890625 * 1274016254880010291769025 := rfl
  have hBridge15 : (q11EdgeS001G022082F00LogP5 * (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561) (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561 : Int) * 4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 = (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561 : Int) * 4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 := rfl
  have hBridge19 : (q11EdgeS001G022082F00LogP5 * (q11EdgeS001G022082F00LogY ^ 2)) = q11EdgeS001G022082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00LogY ^ 2) 5 q11EdgeS001G022082F00LogP5 q11EdgeS001G022082F00LogP6 q11EdgeS001G022082F00LogP5_exact hBridge19
def q11EdgeS001G022082F00LogPositive : QI := ⟨((1171647084953 : Rat) / 549755813888), ((585823542477 : Rat) / 274877906944)⟩
theorem q11EdgeS001G022082F00LogPositive_exact : logPos q11EdgeS001G022082F00LogArgument q11EdgeS001G022082F00LogK = q11EdgeS001G022082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082F00LogArgument q11EdgeS001G022082F00LogK q11EdgeS001G022082F00LogDown q11EdgeS001G022082F00LogUp q11EdgeS001G022082F00LogY q11EdgeS001G022082F00LogH0 q11EdgeS001G022082F00LogP6 q11EdgeS001G022082F00LogPositive
    q11EdgeS001G022082F00LogDown_exact q11EdgeS001G022082F00LogUp_exact q11EdgeS001G022082F00LogY_exact q11EdgeS001G022082F00LogH0_exact q11EdgeS001G022082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00LogDown = N3.frac (578967471457) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082F00LogUp = N3.frac (1157934942915) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082F00LogY = N3.frac (29211657569) (1128723285345) := rfl
  have hBridge7 : q11EdgeS001G022082F00LogH0 = N3.frac (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644) (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375) := rfl
  have hBridge8 : q11EdgeS001G022082F00LogP6 = N3.frac (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561) (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (578967471457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578967471456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1128723285345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128723285344 rfl
  have hInt15 : (0 : Int) * 1128723285345 ≤ (29211657569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29211657569 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G022082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29211657569 : Int) * (86167066088027998161488632834695032674799570764377293015673432064793176171271128428196634339196973958389333171215821966644 : Int) * (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) = (2517082828288866292777967505653081077041511196877173067093027647407722883123062699100701286514928597713479655379809438684472668128436 : Int) * 1128723285345 * 86147824758660459482699012874545917804256162769296714183982840492829551616596029120585608579390936609328237663784755859375 := rfl
  have hBridge21 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0) = N3.frac (2517082828288866292777967505653081077041511196877173067093027647407722883123062699100701286514928597713479655379809438684472668128436) (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2517082828288866292777967505653081077041511196877173067093027647407722883123062699100701286514928597713479655379809438684472668128436 : Int) * (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) = (5034165656577732585555935011306162154083022393754346134186055294815445766246125398201402573029857195426959310759618877368945336256872 : Int) * 1 * 97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) = N3.frac (5034165656577732585555935011306162154083022393754346134186055294815445766246125398201402573029857195426959310759618877368945336256872) (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4826555440878357310720270710389685618723977163945244582436096081713132118657546433673723225830643323203999872002564862035543963964505798541846884410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29211657569 : Int) * (386077428801643986835611389170585098779212372621567158137135738295112829488141842962547081419212483900842817698293015394322561 : Int) * (4826555440878357310720270710389685618723977163945244582436096081713132118657546433673723225830643323203999872002564862035543963964505798541846884410400390625 : Int) = (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * 1128723285345 * 4276119314224208768150750682331920381459539600391696907626886290896228253409645647779292049731026472132003318348326372309552704512257949462890625 := rfl
  have hBridge31 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) = N3.frac (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209) (4826555440878357310720270710389685618723977163945244582436096081713132118657546433673723225830643323203999872002564862035543963964505798541846884410400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1128723285345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29211657569 : Int) * (29211657569 : Int) * (1274016254880010291769025 : Int) = (853320937928514989761 : Int) * 1128723285345 * 1128723285345 := rfl
  have hBridge36 : (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) = N3.frac (853320937928514989761) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G022082F00LogY ^ 2) = (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogY) := pow_two q11EdgeS001G022082F00LogY
  have hBridge38 : (q11EdgeS001G022082F00LogY ^ 2) = N3.frac (853320937928514989761) (1274016254880010291769025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1274016254880010291769025 - (853320937928514989761 : Int) * 1) * (1274016254880010291769025 : Int) = (1273162933942081776779264 : Int) * 1 * 1274016254880010291769025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2)) = N3.frac (1273162933942081776779264) (1274016254880010291769025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4826555440878357310720270710389685618723977163945244582436096081713132118657546433673723225830643323203999872002564862035543963964505798541846884410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1274016254880010291769025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4823322671437623451244400556478274567043414442368897301663298136222622169129979734873654914652819087637914286254614031835089141032661293559132979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1273162933942081776779264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * 1274016254880010291769025 * (4823322671437623451244400556478274567043414442368897301663298136222622169129979734873654914652819087637914286254614031835089141032661293559132979200000000000 : Int) = (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * 4826555440878357310720270710389685618723977163945244582436096081713132118657546433673723225830643323203999872002564862035543963964505798541846884410400390625 * (1273162933942081776779264 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))) = N3.frac (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209) (4823322671437623451244400556478274567043414442368897301663298136222622169129979734873654914652819087637914286254614031835089141032661293559132979200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4823322671437623451244400556478274567043414442368897301663298136222622169129979734873654914652819087637914286254614031835089141032661293559132979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * (2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 : Int) = (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * 1 * 4823322671437623451244400556478274567043414442368897301663298136222622169129979734873654914652819087637914286254614031835089141032661293559132979200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2)))) = N3.frac (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209) (2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G022082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G022082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G022082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G022082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1157934942915 : Int) * 549755813888 - (578967471457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G022082F00LogUp - q11EdgeS001G022082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157934942914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578967471457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1157934942914 : Int) = (1 : Int) * 1099511627776 * (578967471457 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G022082F00LogUp - q11EdgeS001G022082F00LogDown) / q11EdgeS001G022082F00LogDown) = N3.frac (1) (1157934942914) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (185697922850348502872909421424413570831171456031202546114036978244570953511504219792635714214133534874059700020802640225650931929757459802026619699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5034165656577732585555935011306162154083022393754346134186055294815445766246125398201402573029857195426959310759618877368945336256872 : Int) * 2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 - (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * 97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375) * (185697922850348502872909421424413570831171456031202546114036978244570953511504219792635714214133534874059700020802640225650931929757459802026619699200000000000 : Int) = (9613969675918458730330549128833341099200615836043973541904867539089806747042812470248416873880693381414213235329886940219024551195811026353799972499260859219 : Int) * 97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 * 2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) = N3.frac (9613969675918458730330549128833341099200615836043973541904867539089806747042812470248416873880693381414213235329886940219024551195811026353799972499260859219) (185697922850348502872909421424413570831171456031202546114036978244570953511504219792635714214133534874059700020802640225650931929757459802026619699200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G022082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (185697922850348502872909421424413570831171456031202546114036978244570953511504219792635714214133534874059700020802640225650931929757459802026619699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9613969675918458730330549128833341099200615836043973541904867539089806747042812470248416873880693381414213235329886940219024551195811026353799972499260859219 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 185697922850348502872909421424413570831171456031202546114036978244570953511504219792635714214133534874059700020802640225650931929757459802026619699200000000000) * (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 : Int) = (3864862740767484196158842790805535435984316267188598872393645494806590500065248976421632482040860963148105307005465993479962432609118753930619788834250498248402289083 : Int) * 185697922850348502872909421424413570831171456031202546114036978244570953511504219792635714214133534874059700020802640225650931929757459802026619699200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogK : Rat) * L2.lo)) = N3.frac (3864862740767484196158842790805535435984316267188598872393645494806590500065248976421632482040860963148105307005465993479962432609118753930619788834250498248402289083) (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5034165656577732585555935011306162154083022393754346134186055294815445766246125398201402573029857195426959310759618877368945336256872 : Int) * 2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 + (11277961645273602167689823795207526832912391764549250647638481129548835841226285062722497834458397617361345741095628321523396158663114209 : Int) * 97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375) * (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 : Int) = (1922793935183691746413471044441095166604969740101186534834675174166078269355827712839787518685908256214695580367296034658534359064907557573680596186676089481 : Int) * 97237055786920565568659288999545920669078344664923660528858572498171670415787525814668679286056356228797603189346097160522488818359375 * 2411661335718811725622200278239137283521707221184448650831649068111311084564989867436827457326409543818957143127307015917544570516330646779566489600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) = N3.frac (1922793935183691746413471044441095166604969740101186534834675174166078269355827712839787518685908256214695580367296034658534359064907557573680596186676089481) (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157934942914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1922793935183691746413471044441095166604969740101186534834675174166078269355827712839787518685908256214695580367296034658534359064907557573680596186676089481 : Int) * 1157934942914 + (1 : Int) * 37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000) * (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 : Int) = (1922793935215765728459997869938737300786319803829102202966335707949736788377054644876612976257140850232676355700335005469523935993907177547879318746676089481 : Int) * 37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 * 1157934942914 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogUp - q11EdgeS001G022082F00LogDown) / q11EdgeS001G022082F00LogDown)) = N3.frac (1922793935215765728459997869938737300786319803829102202966335707949736788377054644876612976257140850232676355700335005469523935993907177547879318746676089481) (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G022082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1922793935215765728459997869938737300786319803829102202966335707949736788377054644876612976257140850232676355700335005469523935993907177547879318746676089481 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000) * (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 : Int) = (3864862740769050308585859724295881050372497043041868190610640859735813984764317059320737568641832872612236905499745179922841087187596613130449372984869560431918693957 : Int) * 37139584570069700574581884284882714166234291206240509222807395648914190702300843958527142842826706974811940004160528045130186385951491960405323939840000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogUp - q11EdgeS001G022082F00LogDown) / q11EdgeS001G022082F00LogDown)) + ((q11EdgeS001G022082F00LogK : Rat) * L2.hi)) = N3.frac (3864862740769050308585859724295881050372497043041868190610640859735813984764317059320737568641832872612236905499745179922841087187596613130449372984869560431918693957) (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343294169906 : Int) * 1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 ≤ (3864862740767484196158842790805535435984316267188598872393645494806590500065248976421632482040860963148105307005465993479962432609118753930619788834250498248402289083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 860040394869017209374466384200858018341200889431371435431775411399770061218522941483230231686901681565871251231877343393388614391330699938418342039837660933844369408 rfl
  have hInt114 : (3864862740767484196158842790805535435984316267188598872393645494806590500065248976421632482040860963148105307005465993479962432609118753930619788834250498248402289083 : Int) * 1099511627776 < ((2343294169906 : Int)+1) * 1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953415882966417388993789684396930759306957860873340928963116954269868156667260454929227914935496119938618006783773440060233767735206993440747865960162339066155630591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogK : Rat) * L2.lo))) = N3.frac (2343294169906) 1099511627776 := root129_rdn_cert (2343294169906 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343294169908 : Int)-1) * 1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 < (3864862740769050308585859724295881050372497043041868190610640859735813984764317059320737568641832872612236905499745179922841087187596613130449372984869560431918693957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768542940943193152892045972374520434471785543212962752214539738889509181975482487386843243622737626783160902822727298766792337445155937807587553532524819545044549631 rfl
  have hInt118 : (3864862740769050308585859724295881050372497043041868190610640859735813984764317059320737568641832872612236905499745179922841087187596613130449372984869560431918693957 : Int) * 1099511627776 ≤ (2343294169908 : Int) * 1813456277835434598368256068597788777648158750304712364394892365669638217885783396412458146622397801504489258015650783453622382126537693379166208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1044913336892241445476210096223268343176373207091749612180352626780129035910300909025614902999660174721328355192923484686830044681381755571578654467475180454955450368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogUp - q11EdgeS001G022082F00LogDown) / q11EdgeS001G022082F00LogDown)) + ((q11EdgeS001G022082F00LogK : Rat) * L2.hi))) = N3.frac (2343294169908) 1099511627776 := root129_rup_cert (2343294169908 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G022082F00LogPositive.lo = N3.frac (1171647084953) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G022082F00LogPositive.hi = N3.frac (585823542477) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343294169906 : Int) * 549755813888 = (1171647084953 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogK : Rat) * L2.lo))) = q11EdgeS001G022082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343294169908 : Int) * 274877906944 = (585823542477 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G022082F00LogY * q11EdgeS001G022082F00LogP6) / ((1 : Rat) - (q11EdgeS001G022082F00LogY ^ 2))))) + ((q11EdgeS001G022082F00LogUp - q11EdgeS001G022082F00LogDown) / q11EdgeS001G022082F00LogDown)) + ((q11EdgeS001G022082F00LogK : Rat) * L2.hi))) = q11EdgeS001G022082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G022082F00LogValue : QI := ⟨((1171647084953 : Rat) / 549755813888), ((585823542477 : Rat) / 274877906944)⟩
theorem q11EdgeS001G022082F00LogValue_exact : logI q11EdgeS001G022082F00LogArgument = q11EdgeS001G022082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082F00LogArgument q11EdgeS001G022082F00LogK q11EdgeS001G022082F00LogPositive q11EdgeS001G022082F00LogValue q11EdgeS001G022082F00LogK_exact q11EdgeS001G022082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00LogArgument = N3.frac (826553747596579550851713272572755256766761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (826553747596579550851713272572755256766761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826553747596579550851713272572755256766760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F00LogPositive.lo = N3.frac (1171647084953) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G022082F00LogPositive.hi = N3.frac (585823542477) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G022082F00LogValue.lo = N3.frac (1171647084953) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G022082F00LogValue.hi = N3.frac (585823542477) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1171647084953 : Int) * 549755813888 = (1171647084953 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G022082F00LogPositive.lo = q11EdgeS001G022082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585823542477 : Int) * 274877906944 = (585823542477 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G022082F00LogPositive.hi = q11EdgeS001G022082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082F00AtanMagnitude : Rat := ((908501579579974607181 : Rat) / 34331144712500000000)
def q11EdgeS001G022082F00AtanReduced : Rat := ((34331144712500000000 : Rat) / 908501579579974607181)
def q11EdgeS001G022082F00AtanRatio : Rat := ((34331144712500000000 : Rat) / 908501579579974607181)
def q11EdgeS001G022082F00AtanDown : Rat := ((20774588429 : Rat) / 549755813888)
def q11EdgeS001G022082F00AtanUp : Rat := ((41549176859 : Rat) / 1099511627776)
def q11EdgeS001G022082F00AtanIndex : Nat := 0
theorem q11EdgeS001G022082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082F00AtanArgument = q11EdgeS001G022082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082F00AtanArgument = N3.frac (908501579579974607181) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (908501579579974607181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908501579579974607181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082F00AtanMagnitude = N3.frac (908501579579974607181) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908501579579974607181 : Int) * 34331144712500000000 = (908501579579974607181 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082F00AtanArgument = q11EdgeS001G022082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082F00AtanMagnitude = q11EdgeS001G022082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G022082F00AtanMagnitude = N3.frac (908501579579974607181) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (908501579579974607181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874170434867474607180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (908501579579974607181 : Int) = (34331144712500000000 : Int) * 1 * (908501579579974607181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082F00AtanMagnitude) = N3.frac (34331144712500000000) (908501579579974607181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082F00AtanReduced = N3.frac (34331144712500000000) (908501579579974607181) := rfl
  have hInt14 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 908501579579974607181 = (34331144712500000000 : Int) * 908501579579974607181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082F00AtanMagnitude) = q11EdgeS001G022082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082F00AtanIndex_exact : atIdx q11EdgeS001G022082F00AtanReduced = q11EdgeS001G022082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G022082F00AtanReduced = N3.frac (34331144712500000000) (908501579579974607181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908501579579974607181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908501579579974607180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 908501579579974607181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633852421879974607180 rfl
  have hBridge13 : q11EdgeS001G022082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082F00AtanIndex]
theorem q11EdgeS001G022082F00AtanRatio_exact : (q11EdgeS001G022082F00AtanReduced - (q11EdgeS001G022082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082F00AtanReduced * ((q11EdgeS001G022082F00AtanIndex : Rat) / 4)) = q11EdgeS001G022082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G022082F00AtanReduced = N3.frac (34331144712500000000) (908501579579974607181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 908501579579974607181) * (908501579579974607181 : Int) = (34331144712500000000 : Int) * 908501579579974607181 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082F00AtanReduced - ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (908501579579974607181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908501579579974607181 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082F00AtanReduced * ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082F00AtanReduced * ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (908501579579974607181 : Int) = (34331144712500000000 : Int) * 908501579579974607181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F00AtanReduced - ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F00AtanReduced * ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (908501579579974607181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082F00AtanRatio = N3.frac (34331144712500000000) (908501579579974607181) := rfl
  have hInt35 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908501579579974607181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 908501579579974607181 = (34331144712500000000 : Int) * 908501579579974607181 := rfl
  have hBridge38 : ((q11EdgeS001G022082F00AtanReduced - ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082F00AtanReduced * ((q11EdgeS001G022082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082F00AtanDown_exact : rdn q11EdgeS001G022082F00AtanRatio = q11EdgeS001G022082F00AtanDown := by
  have hBridge1 : q11EdgeS001G022082F00AtanRatio = N3.frac (34331144712500000000) (908501579579974607181) := rfl
  have hInt2 : 0 < (908501579579974607181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41549176858 : Int) * 908501579579974607181 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513564225487554182702 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((41549176858 : Int)+1) * 908501579579974607181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394937354092420424478 rfl
  have hBridge5 : (rdn q11EdgeS001G022082F00AtanRatio) = N3.frac (41549176858) 1099511627776 := root129_rdn_cert (41549176858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41549176858 : Int) * 549755813888 = (20774588429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082F00AtanRatio) = q11EdgeS001G022082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082F00AtanUp_exact : rup q11EdgeS001G022082F00AtanRatio = q11EdgeS001G022082F00AtanUp := by
  have hBridge1 : q11EdgeS001G022082F00AtanRatio = N3.frac (34331144712500000000) (908501579579974607181) := rfl
  have hInt2 : 0 < (908501579579974607181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41549176859 : Int)-1) * 908501579579974607181 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513564225487554182701 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (41549176859 : Int) * 908501579579974607181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394937354092420424479 rfl
  have hBridge5 : (rup q11EdgeS001G022082F00AtanRatio) = N3.frac (41549176859) 1099511627776 := root129_rup_cert (41549176859 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082F00AtanUp = N3.frac (41549176859) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41549176859 : Int) * 1099511627776 = (41549176859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082F00AtanRatio) = q11EdgeS001G022082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082F00AtanH0 : Rat := ((1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G022082F00AtanH1 : Rat := ((1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G022082F00AtanH2 : Rat := ((2730306911883066065268494395155166681699071133718800236729938909344715131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G022082F00AtanH3 : Rat := ((9033009380668547587286614048340739189347097130159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G022082F00AtanH4 : Rat := ((3320661752220681164249615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G022082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082F00AtanP1 : Rat := ((431583524394340688041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G022082F00AtanP2 : Rat := ((186264338528640463758143451212649280417681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G022082F00AtanP3 : Rat := ((80388619691171233690619660434576862986701390930175873401652921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G022082F00AtanP4 : Rat := ((34694403807511976323307904020743810600078576650222154114880505976419528013817417761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G022082F00AtanP5 : Rat := ((14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G022082F00AtanP6 : Rat := ((6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G022082F00AtanH6_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 6 0 = q11EdgeS001G022082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082F00AtanH5_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 5 1 = q11EdgeS001G022082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-431583524394340688041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH6)) = q11EdgeS001G022082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F00AtanDown ^ 2) 5 0 q11EdgeS001G022082F00AtanH6 q11EdgeS001G022082F00AtanH5 q11EdgeS001G022082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25ef1913e127509b : q11EdgeS001G022082F00AtanH4 = N3.frac (3320661752220681164249615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanH4_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 4 2 = q11EdgeS001G022082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH4 = N3.frac (3320661752220681164249615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_25ef1913e127509b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-431583524394340688041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-431583524394340688041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH5) = N3.frac (-431583524394340688041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-431583524394340688041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320661752220681164249615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH5)) = N3.frac (3320661752220681164249615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320661752220681164249615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320661752220681164249615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH5)) = q11EdgeS001G022082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F00AtanDown ^ 2) 4 1 q11EdgeS001G022082F00AtanH5 q11EdgeS001G022082F00AtanH4 q11EdgeS001G022082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7428f591fa3f50e : q11EdgeS001G022082F00AtanH3 = N3.frac (9033009380668547587286614048340739189347097130159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanH3_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 3 3 = q11EdgeS001G022082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH3 = N3.frac (9033009380668547587286614048340739189347097130159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7428f591fa3f50e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F00AtanH4 = N3.frac (3320661752220681164249615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_25ef1913e127509b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-431583524394340688041 : Int) * (3320661752220681164249615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1433142902344888442669407727323142110569354215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH4) = N3.frac (-1433142902344888442669407727323142110569354215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1433142902344888442669407727323142110569354215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033009380668547587286614048340739189347097130159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH4)) = N3.frac (9033009380668547587286614048340739189347097130159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033009380668547587286614048340739189347097130159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033009380668547587286614048340739189347097130159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH4)) = q11EdgeS001G022082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F00AtanDown ^ 2) 3 2 q11EdgeS001G022082F00AtanH4 q11EdgeS001G022082F00AtanH3 q11EdgeS001G022082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a729eaa4c61a1b7e : q11EdgeS001G022082F00AtanH2 = N3.frac (2730306911883066065268494395155166681699071133718800236729938909344715131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanH2_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 2 4 = q11EdgeS001G022082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH2 = N3.frac (2730306911883066065268494395155166681699071133718800236729938909344715131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a729eaa4c61a1b7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F00AtanH3 = N3.frac (9033009380668547587286614048340739189347097130159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7428f591fa3f50e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-431583524394340688041 : Int) * (9033009380668547587286614048340739189347097130159 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-556928289199438911133785261307079494313603852134567822884136655961217 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH3) = N3.frac (-556928289199438911133785261307079494313603852134567822884136655961217) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-556928289199438911133785261307079494313603852134567822884136655961217 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2730306911883066065268494395155166681699071133718800236729938909344715131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH3)) = N3.frac (2730306911883066065268494395155166681699071133718800236729938909344715131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2730306911883066065268494395155166681699071133718800236729938909344715131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2730306911883066065268494395155166681699071133718800236729938909344715131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH3)) = q11EdgeS001G022082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F00AtanDown ^ 2) 2 3 q11EdgeS001G022082F00AtanH3 q11EdgeS001G022082F00AtanH2 q11EdgeS001G022082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df87453744c09a66 : q11EdgeS001G022082F00AtanH1 = N3.frac (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanH1_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 1 5 = q11EdgeS001G022082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH1 = N3.frac (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_df87453744c09a66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F00AtanH2 = N3.frac (2730306911883066065268494395155166681699071133718800236729938909344715131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a729eaa4c61a1b7e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-431583524394340688041 : Int) * (2730306911883066065268494395155166681699071133718800236729938909344715131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-1178355479708722234568457048349952056480711993634285585001214871168826476427993733205683448371 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH2) = N3.frac (-1178355479708722234568457048349952056480711993634285585001214871168826476427993733205683448371) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-1178355479708722234568457048349952056480711993634285585001214871168826476427993733205683448371 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH2)) = N3.frac (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH2)) = q11EdgeS001G022082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F00AtanDown ^ 2) 1 4 q11EdgeS001G022082F00AtanH2 q11EdgeS001G022082F00AtanH1 q11EdgeS001G022082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7eb7b14c702554a : q11EdgeS001G022082F00AtanH0 = N3.frac (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanH0_exact : hsum (-q11EdgeS001G022082F00AtanDown ^ 2) 0 6 = q11EdgeS001G022082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge8 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (-431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082F00AtanH0 = N3.frac (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7eb7b14c702554a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082F00AtanH1 = N3.frac (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_df87453744c09a66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-431583524394340688041 : Int) * (1375532038766190354309097877006244184308543687181552070044927946420496231155625485773781599147469 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-593656965208045295757028036065900661073041512715253803617365156826025661444591106473017263974167959787034184483718229 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH1) = N3.frac (-593656965208045295757028036065900661073041512715253803617365156826025661444591106473017263974167959787034184483718229) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-593656965208045295757028036065900661073041512715253803617365156826025661444591106473017263974167959787034184483718229 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH1)) = N3.frac (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082F00AtanDown ^ 2)) * q11EdgeS001G022082F00AtanH1)) = q11EdgeS001G022082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082F00AtanDown ^ 2) 0 5 q11EdgeS001G022082F00AtanH1 q11EdgeS001G022082F00AtanH0 q11EdgeS001G022082F00AtanH1_exact hBridge33
theorem q11EdgeS001G022082F00AtanP0_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e768462db26d0914 : q11EdgeS001G022082F00AtanP1 = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanP1_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP1 = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e768462db26d0914
  have hBridge2 : q11EdgeS001G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge10 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (431583524394340688041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00AtanP0 * (q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (431583524394340688041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (431583524394340688041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F00AtanP0 * (q11EdgeS001G022082F00AtanDown ^ 2)) = q11EdgeS001G022082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00AtanDown ^ 2) 0 q11EdgeS001G022082F00AtanP0 q11EdgeS001G022082F00AtanP1 q11EdgeS001G022082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8632a44e3fb4145 : q11EdgeS001G022082F00AtanP2 = N3.frac (186264338528640463758143451212649280417681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanP2_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP2 = N3.frac (186264338528640463758143451212649280417681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8632a44e3fb4145
  have hBridge2 : q11EdgeS001G022082F00AtanP1 = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e768462db26d0914
  have hBridge3 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge10 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (431583524394340688041 : Int) * (431583524394340688041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (186264338528640463758143451212649280417681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00AtanP1 * (q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (186264338528640463758143451212649280417681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186264338528640463758143451212649280417681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (186264338528640463758143451212649280417681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F00AtanP1 * (q11EdgeS001G022082F00AtanDown ^ 2)) = q11EdgeS001G022082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00AtanDown ^ 2) 1 q11EdgeS001G022082F00AtanP1 q11EdgeS001G022082F00AtanP2 q11EdgeS001G022082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_240d836e9094cb8c : q11EdgeS001G022082F00AtanP3 = N3.frac (80388619691171233690619660434576862986701390930175873401652921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanP3_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP3 = N3.frac (80388619691171233690619660434576862986701390930175873401652921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_240d836e9094cb8c
  have hBridge2 : q11EdgeS001G022082F00AtanP2 = N3.frac (186264338528640463758143451212649280417681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8632a44e3fb4145
  have hBridge3 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge10 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186264338528640463758143451212649280417681 : Int) * (431583524394340688041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (80388619691171233690619660434576862986701390930175873401652921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00AtanP2 * (q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (80388619691171233690619660434576862986701390930175873401652921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80388619691171233690619660434576862986701390930175873401652921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (80388619691171233690619660434576862986701390930175873401652921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F00AtanP2 * (q11EdgeS001G022082F00AtanDown ^ 2)) = q11EdgeS001G022082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00AtanDown ^ 2) 2 q11EdgeS001G022082F00AtanP2 q11EdgeS001G022082F00AtanP3 q11EdgeS001G022082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7c00971ee53ff7c : q11EdgeS001G022082F00AtanP4 = N3.frac (34694403807511976323307904020743810600078576650222154114880505976419528013817417761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanP4_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP4 = N3.frac (34694403807511976323307904020743810600078576650222154114880505976419528013817417761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7c00971ee53ff7c
  have hBridge2 : q11EdgeS001G022082F00AtanP3 = N3.frac (80388619691171233690619660434576862986701390930175873401652921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_240d836e9094cb8c
  have hBridge3 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge10 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80388619691171233690619660434576862986701390930175873401652921 : Int) * (431583524394340688041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (34694403807511976323307904020743810600078576650222154114880505976419528013817417761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00AtanP3 * (q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (34694403807511976323307904020743810600078576650222154114880505976419528013817417761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34694403807511976323307904020743810600078576650222154114880505976419528013817417761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (34694403807511976323307904020743810600078576650222154114880505976419528013817417761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F00AtanP3 * (q11EdgeS001G022082F00AtanDown ^ 2)) = q11EdgeS001G022082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00AtanDown ^ 2) 3 q11EdgeS001G022082F00AtanP3 q11EdgeS001G022082F00AtanP4 q11EdgeS001G022082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_955b31fc8ee2693b : q11EdgeS001G022082F00AtanP5 = N3.frac (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanP5_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP5 = N3.frac (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_955b31fc8ee2693b
  have hBridge2 : q11EdgeS001G022082F00AtanP4 = N3.frac (34694403807511976323307904020743810600078576650222154114880505976419528013817417761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7c00971ee53ff7c
  have hBridge3 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge10 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34694403807511976323307904020743810600078576650222154114880505976419528013817417761 : Int) * (431583524394340688041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00AtanP4 * (q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F00AtanP4 * (q11EdgeS001G022082F00AtanDown ^ 2)) = q11EdgeS001G022082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00AtanDown ^ 2) 4 q11EdgeS001G022082F00AtanP4 q11EdgeS001G022082F00AtanP5 q11EdgeS001G022082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ad3193f04605462 : q11EdgeS001G022082F00AtanP6 = N3.frac (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanP6_exact : (q11EdgeS001G022082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G022082F00AtanP6 = N3.frac (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ad3193f04605462
  have hBridge2 : q11EdgeS001G022082F00AtanP5 = N3.frac (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_955b31fc8ee2693b
  have hBridge3 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20774588429 : Int) * (20774588429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (431583524394340688041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082F00AtanDown ^ 2) = (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanDown) := pow_two q11EdgeS001G022082F00AtanDown
  have hBridge10 : (q11EdgeS001G022082F00AtanDown ^ 2) = N3.frac (431583524394340688041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14973533072006451482444351422007323216604171396234167660683790857369318885859531048509804438822673696201 : Int) * (431583524394340688041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082F00AtanP5 * (q11EdgeS001G022082F00AtanDown ^ 2)) = N3.frac (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082F00AtanP5 * (q11EdgeS001G022082F00AtanDown ^ 2)) = q11EdgeS001G022082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082F00AtanDown ^ 2) 5 q11EdgeS001G022082F00AtanP5 q11EdgeS001G022082F00AtanP6 q11EdgeS001G022082F00AtanP5_exact hBridge19
def q11EdgeS001G022082F00AtanSeries : QI := ⟨((101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Rat) / (6435 * 2 ^ 507)), ((101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G022082F00AtanShifted : QI := ⟨((101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Rat) / (6435 * 2 ^ 507)), ((101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G022082F00AtanPositive : QI := ⟨((78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353 : Rat) / (122737884521484375 * 2 ^ 507)), ((78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G022082F00AtanValue : QI := ⟨((1685579409663 : Rat) / 1099511627776), ((1685579409665 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec502670756e902f : q11EdgeS001G022082F00AtanSeries.lo = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79ad1369a52a515d : q11EdgeS001G022082F00AtanSeries.hi = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanSeries_exact : atser q11EdgeS001G022082F00AtanRatio = q11EdgeS001G022082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082F00AtanRatio q11EdgeS001G022082F00AtanDown q11EdgeS001G022082F00AtanUp q11EdgeS001G022082F00AtanH0 q11EdgeS001G022082F00AtanP6 q11EdgeS001G022082F00AtanSeries
    q11EdgeS001G022082F00AtanDown_exact q11EdgeS001G022082F00AtanUp_exact q11EdgeS001G022082F00AtanH0_exact q11EdgeS001G022082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00AtanDown = N3.frac (20774588429) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G022082F00AtanUp = N3.frac (41549176859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082F00AtanH0 = N3.frac (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7eb7b14c702554a
  have hBridge7 : q11EdgeS001G022082F00AtanP6 = N3.frac (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ad3193f04605462
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20774588429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20774588429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (20774588429 : Int) * (1247661899336569056149242962336483784683853098575630096636984569889678440059587041063130937690779959540966940548436212651 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (25919662457261650290437514142465198837839302004805081386978851459081655527392667013788467836662797327464859954589073857384048015279 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanH0) = N3.frac (25919662457261650290437514142465198837839302004805081386978851459081655527392667013788467836662797327464859954589073857384048015279) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20774588429 : Int) * (6462330175851763415548049794582321679877408190863104632146420019569429525470172683596659367604890355048222029675134947832241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) = N3.frac (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) / (13 : Rat)) = N3.frac (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((25919662457261650290437514142465198837839302004805081386978851459081655527392667013788467836662797327464859954589073857384048015279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanH0) - ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) / (13 : Rat))) = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((25919662457261650290437514142465198837839302004805081386978851459081655527392667013788467836662797327464859954589073857384048015279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (134252249695627579471890033956045726858737046340414477014005318772321024181963610217279037801299012613798495114711953116249192511739389 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (101838584835908614979596323891348013044056220285199852655193464673403642849211565696871650770373525146330439586219229087333529258566254376509353375857902643 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanH0) + ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) / (13 : Rat))) = N3.frac (101838584835908614979596323891348013044056220285199852655193464673403642849211565696871650770373525146330439586219229087333529258566254376509353375857902643) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41549176859 : Int) * 549755813888 - (20774588429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G022082F00AtanUp - q11EdgeS001G022082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((101838584835908614979596323891348013044056220285199852655193464673403642849211565696871650770373525146330439586219229087333529258566254376509353375857902643 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanH0) + ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F00AtanUp - q11EdgeS001G022082F00AtanDown)) = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082F00AtanSeries.lo = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec502670756e902f
  have hBridge52 : q11EdgeS001G022082F00AtanSeries.hi = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79ad1369a52a515d
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanH0) - ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) / (13 : Rat))) = q11EdgeS001G022082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanH0) + ((q11EdgeS001G022082F00AtanDown * q11EdgeS001G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G022082F00AtanUp - q11EdgeS001G022082F00AtanDown)) = q11EdgeS001G022082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db243705c0caebb8 : q11EdgeS001G022082F00AtanShifted.lo = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad44ef4c36eb76ad : q11EdgeS001G022082F00AtanShifted.hi = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanShifted_exact : atanS q11EdgeS001G022082F00AtanReduced = q11EdgeS001G022082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082F00AtanReduced q11EdgeS001G022082F00AtanRatio q11EdgeS001G022082F00AtanIndex q11EdgeS001G022082F00AtanSeries q11EdgeS001G022082F00AtanShifted
    q11EdgeS001G022082F00AtanIndex_exact q11EdgeS001G022082F00AtanRatio_exact q11EdgeS001G022082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00AtanSeries.lo = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec502670756e902f
  have hBridge5 : q11EdgeS001G022082F00AtanSeries.hi = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79ad1369a52a515d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082F00AtanSeries.lo) = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082F00AtanSeries.hi) = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082F00AtanShifted.lo = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db243705c0caebb8
  have hBridge17 : q11EdgeS001G022082F00AtanShifted.hi = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad44ef4c36eb76ad
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082F00AtanSeries.lo) = q11EdgeS001G022082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082F00AtanSeries.hi) = q11EdgeS001G022082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_27f86bc38584e24c : q11EdgeS001G022082F00AtanPositive.lo = N3.frac (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14655f29c802e046 : q11EdgeS001G022082F00AtanPositive.hi = N3.frac (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082F00AtanPositive_exact : atanP q11EdgeS001G022082F00AtanMagnitude = q11EdgeS001G022082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082F00AtanMagnitude q11EdgeS001G022082F00AtanReduced q11EdgeS001G022082F00AtanShifted q11EdgeS001G022082F00AtanPositive
    q11EdgeS001G022082F00AtanReduced_exact q11EdgeS001G022082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00AtanMagnitude = N3.frac (908501579579974607181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (908501579579974607181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874170434867474607180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082F00AtanShifted.lo = N3.frac (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db243705c0caebb8
  have hBridge24 : q11EdgeS001G022082F00AtanShifted.hi = N3.frac (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad44ef4c36eb76ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (101838584838360818583268615152205017215652780975811697021410394526403969391593068033212616562057383761224674307216969114404604895569697702131450557980214323 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F00AtanShifted.hi) = N3.frac (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (101838584835908614846686596692676709366885086668714583065043788796393310605346300112273836830229551031224192162933206599673019095001420791422652789235907533 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F00AtanShifted.lo) = N3.frac (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082F00AtanPositive.lo = N3.frac (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27f86bc38584e24c
  have hBridge46 : q11EdgeS001G022082F00AtanPositive.hi = N3.frac (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14655f29c802e046
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082F00AtanShifted.hi) = q11EdgeS001G022082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082F00AtanShifted.lo) = q11EdgeS001G022082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082F00AtanValue_exact : atanI q11EdgeS001G022082F00AtanArgument = q11EdgeS001G022082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082F00AtanArgument q11EdgeS001G022082F00AtanMagnitude q11EdgeS001G022082F00AtanPositive q11EdgeS001G022082F00AtanValue
    q11EdgeS001G022082F00AtanMagnitude_exact q11EdgeS001G022082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00AtanArgument = N3.frac (908501579579974607181) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (908501579579974607181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908501579579974607181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082F00AtanPositive.lo = N3.frac (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27f86bc38584e24c
  have hBridge10 : q11EdgeS001G022082F00AtanPositive.hi = N3.frac (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14655f29c802e046
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1685579409663 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2866757593557168023887059073345724589326914755489807183750669482684294322451308529505630312169586784522915486551717608505347499185715970197141548952295106028751896444928 rfl
  have hInt13 : (78838041356116459275061796835769312461744320828579995604777986298850256161322639026932109552441880699087888491839635513971222908890504014713212896692454823746437882715353 : Int) * 1099511627776 < ((1685579409663 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48559679324928361599000821051374979865053191607515861567042738607400229554169982390108244307257154551575609445969886534425104272964607526624560294401304893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G022082F00AtanPositive.lo) = N3.frac (1685579409663) 1099511627776 := root129_rdn_cert (1685579409663 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1685579409665 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2866760663595997000185308067028299159488173930729961233092282322051171938253465996562853197218052987915546199158831002255273982903991010332374696996543887170034410192895 rfl
  have hInt17 : (78838041356163231349762403188367269663248646976699195325253290412856955090446608202105027817955126175177971455640423748596882804224351447939858521198506482238541997400871 : Int) * 1099511627776 ≤ (1685579409665 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48559676254889532622702572057692405294891932432275707517701125768033351938367824923051021422208688348182978733362773140675177789246332486489327146357056112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G022082F00AtanPositive.hi) = N3.frac (1685579409665) 1099511627776 := root129_rup_cert (1685579409665 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082F00AtanValue.lo = N3.frac (1685579409663) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082F00AtanValue.hi = N3.frac (1685579409665) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685579409663 : Int) * 1099511627776 = (1685579409663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082F00AtanPositive.lo) = q11EdgeS001G022082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685579409665 : Int) * 1099511627776 = (1685579409665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082F00AtanPositive.hi) = q11EdgeS001G022082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082F00 : EV := ⟨⟨((393983011177 : Rat) / 1099511627776), ((393983011181 : Rat) / 1099511627776)⟩, ⟨((1171647084953 : Rat) / 1099511627776), ((585823542477 : Rat) / 549755813888)⟩, ⟨((1685579409663 : Rat) / 1099511627776), ((1685579409665 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082F00AtU_exact : edge q11EdgeS001G022082F00U q11EdgeS001G022082Y = q11EdgeS001G022082F00 := by
  refine q11Edge082_exact q11EdgeS001G022082F00U q11EdgeS001G022082Y q11EdgeS001G022082F00LogArgument q11EdgeS001G022082F00AtanArgument q11EdgeS001G022082F00LogValue q11EdgeS001G022082F00AtanValue q11EdgeS001G022082F00
    q11EdgeS001G022082F00LogArgument_exact q11EdgeS001G022082F00AtanArgument_exact q11EdgeS001G022082F00LogValue_exact q11EdgeS001G022082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082F00U = N3.frac (908501579579974607181) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (908501579579974607181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908501579579974607181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082F00LogValue.lo = N3.frac (1171647084953) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G022082F00LogValue.hi = N3.frac (585823542477) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1171647084953 : Int) * (1099511627776 : Int) = (1171647084953 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) = N3.frac (1171647084953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585823542477 : Int) * (549755813888 : Int) = (585823542477 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) = N3.frac (585823542477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082F00AtanValue.lo = N3.frac (1685579409663) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082F00AtanValue.hi = N3.frac (1685579409665) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1171647084953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72135457177 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) - (1 : Rat)) = N3.frac (72135457177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908501579579974607181 : Int) * (72135457177 : Int) * (344388163192558841378866462720000 : Int) = (65535176789028115923052422188037 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) - (1 : Rat))) = N3.frac (65535176789028115923052422188037) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1685579409663 : Int) * (2152426019953492758617915392 : Int) = (361674191484692336605546875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.lo) = N3.frac (361674191484692336605546875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((65535176789028115923052422188037 : Int) * 2152426019953492758617915392 + (361674191484692336605546875 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (123403047426578889779939922188037 : Int) * 344388163192558841378866462720000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.lo)) = N3.frac (123403047426578889779939922188037) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585823542477 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36067728589 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) - (1 : Rat)) = N3.frac (36067728589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908501579579974607181 : Int) * (36067728589 : Int) * (172194081596279420689433231360000 : Int) = (32767588394968308751316198397609 : Int) * 313219209776942845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) - (1 : Rat))) = N3.frac (32767588394968308751316198397609) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1685579409665 : Int) * (2152426019953492758617915392 : Int) = (361674191485121475914453125 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.hi) = N3.frac (361674191485121475914453125) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((32767588394968308751316198397609 : Int) * 2152426019953492758617915392 + (361674191485121475914453125 : Int) * 172194081596279420689433231360000) * (172194081596279420689433231360000 : Int) = (61701523713778026824472448397609 : Int) * 172194081596279420689433231360000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.hi)) = N3.frac (61701523713778026824472448397609) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (393983011177 : Int) * 344388163192558841378866462720000 ≤ (123403047426578889779939922188037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196272942620518603051127602675712 rfl
  have hInt80 : (123403047426578889779939922188037 : Int) * 1099511627776 < ((393983011177 : Int)+1) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148115220572040238327738860044287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.lo))) = N3.frac (393983011177) 1099511627776 := root129_rdn_cert (393983011177 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172194081596279420689433231360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((393983011181 : Int)-1) * 172194081596279420689433231360000 < (61701523713778026824472448397609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118755744628197871348827851587583 rfl
  have hInt84 : (61701523713778026824472448397609 : Int) * 1099511627776 ≤ (393983011181 : Int) * 172194081596279420689433231360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53438336968081549340605379772416 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.hi))) = N3.frac (393983011181) 1099511627776 := root129_rup_cert (393983011181 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082F00.g.lo = N3.frac (393983011177) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (393983011177 : Int) * 1099511627776 = (393983011177 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.lo))) = q11EdgeS001G022082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082F00.g.hi = N3.frac (393983011181) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (393983011181 : Int) * 1099511627776 = (393983011181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082F00AtanValue.hi))) = q11EdgeS001G022082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082F00.l.lo = N3.frac (1171647084953) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1171647084953 : Int) * 1099511627776 = (1171647084953 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.lo) = q11EdgeS001G022082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082F00.l.hi = N3.frac (585823542477) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585823542477 : Int) * 549755813888 = (585823542477 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082F00LogValue.hi) = q11EdgeS001G022082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082F00.a.lo = N3.frac (1685579409663) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685579409663 : Int) * 1099511627776 = (1685579409663 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082F00AtanValue.lo = q11EdgeS001G022082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082F00.a.hi = N3.frac (1685579409665) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685579409665 : Int) * 1099511627776 = (1685579409665 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082F00AtanValue.hi = q11EdgeS001G022082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082F00_exact : edge (q11EdgeS001G022082X + frequencyEdge 0) q11EdgeS001G022082Y = q11EdgeS001G022082F00 := by
  rw [q11EdgeS001G022082F00U_exact]
  exact q11EdgeS001G022082F00AtU_exact

end Li2Lean.P0.Q11Data
end
