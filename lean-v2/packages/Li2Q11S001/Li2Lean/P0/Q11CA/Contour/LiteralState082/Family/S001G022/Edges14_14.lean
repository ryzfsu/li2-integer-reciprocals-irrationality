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
def q11EdgeS001G022082E0U : Rat := ((751891974691503184681 : Rat) / 313219209776942845000)
def q11EdgeS001G022082E0LogArgument : Rat := ((566520169102758682300000205011965193071761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082E0AtanArgument : Rat := ((15997701589180918823 : Rat) / 730449887500000000)
theorem q11EdgeS001G022082E0U_exact : q11EdgeS001G022082X = q11EdgeS001G022082E0U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082E0U = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751891974691503184681 : Int) * 313219209776942845000 = (751891974691503184681 : Int) * 313219209776942845000 := rfl
  have hBridge6 : q11EdgeS001G022082X = q11EdgeS001G022082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G022082E0LogArgument_exact : q11EdgeS001G022082E0U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082E0LogArgument := by
  have hBridge1 : q11EdgeS001G022082E0U = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751891974691503184681 : Int) * (751891974691503184681 : Int) * (98106273373292528301859394396694025000000 : Int) = (565341541605488065592343955011965193071761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082E0U * q11EdgeS001G022082E0U) = N3.frac (565341541605488065592343955011965193071761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0U ^ 2) = (q11EdgeS001G022082E0U * q11EdgeS001G022082E0U) := pow_two q11EdgeS001G022082E0U
  have hBridge8 : (q11EdgeS001G022082E0U ^ 2) = N3.frac (565341541605488065592343955011965193071761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((565341541605488065592343955011965193071761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (566520169102758682300000205011965193071761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082E0U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (566520169102758682300000205011965193071761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082E0LogArgument = N3.frac (566520169102758682300000205011965193071761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566520169102758682300000205011965193071761 : Int) * 98106273373292528301859394396694025000000 = (566520169102758682300000205011965193071761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082E0U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082E0AtanArgument_exact : q11EdgeS001G022082E0U / q11EdgeS001G022082Y = q11EdgeS001G022082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G022082E0U = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (730449887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751891974691503184681 : Int) * 62643841955388569 * (730449887500000000 : Int) = (15997701589180918823 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082E0U / q11EdgeS001G022082Y) = N3.frac (15997701589180918823) (730449887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082E0AtanArgument = N3.frac (15997701589180918823) (730449887500000000) := rfl
  have hInt10 : (730449887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (730449887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15997701589180918823 : Int) * 730449887500000000 = (15997701589180918823 : Int) * 730449887500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082E0U / q11EdgeS001G022082Y) = q11EdgeS001G022082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082E0LogK : Int := 3
def q11EdgeS001G022082E0LogDown : Rat := ((793648932785 : Rat) / 1099511627776)
def q11EdgeS001G022082E0LogUp : Rat := ((396824466393 : Rat) / 549755813888)
def q11EdgeS001G022082E0LogY : Rat := ((-305862694991 : Rat) / 1893160560561)
theorem q11EdgeS001G022082E0LogK_exact : logRed q11EdgeS001G022082E0LogArgument = q11EdgeS001G022082E0LogK := by
  have hBridge1 : q11EdgeS001G022082E0LogArgument = N3.frac (566520169102758682300000205011965193071761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (30180574683112224170354162520218902809841 : Int) * 566520169102758682300000205011965193071761 + (-174279418483647523861289611771834861865314 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082E0LogArgument.num = (566520169102758682300000205011965193071761 : Int) ∧ q11EdgeS001G022082E0LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (30180574683112224170354162520218902809841) (-174279418483647523861289611771834861865314) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566520169102758682300000205011965193071761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (566520169102758682300000205011965193071761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 566520169102758682300000205011965193071761 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392425093493170113207437577586776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566520169102758682300000205011965193071761 : Int) * 1 * (392425093493170113207437577586776100000000 : Int) = (566520169102758682300000205011965193071761 : Int) * 98106273373292528301859394396694025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082E0LogArgument / pow2z (2 : Int)) = N3.frac (566520169102758682300000205011965193071761) (392425093493170113207437577586776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392425093493170113207437577586776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392425093493170113207437577586776099999999 rfl
  have hInt41 : (4 : Int) * 392425093493170113207437577586776100000000 < (566520169102758682300000205011965193071761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129860133335595594070250304688791179215282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G022082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566520169102758682300000205011965193071761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G022082E0LogDown_exact : rdn (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK) = q11EdgeS001G022082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogArgument = N3.frac (566520169102758682300000205011965193071761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784850186986340226414875155173552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566520169102758682300000205011965193071761 : Int) * 1 * (784850186986340226414875155173552200000000 : Int) = (566520169102758682300000205011965193071761 : Int) * 98106273373292528301859394396694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK) = N3.frac (566520169102758682300000205011965193071761) (784850186986340226414875155173552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784850186986340226414875155173552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793648932785 : Int) * 784850186986340226414875155173552200000000 ≤ (566520169102758682300000205011965193071761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292364120709131425338588003497177688833536 rfl
  have hInt18 : (566520169102758682300000205011965193071761 : Int) * 1099511627776 < ((793648932785 : Int)+1) * 784850186986340226414875155173552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492486066277208801076287151676374511166463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK)) = N3.frac (793648932785) 1099511627776 := root129_rdn_cert (793648932785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082E0LogDown = N3.frac (793648932785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793648932785 : Int) * 1099511627776 = (793648932785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK)) = q11EdgeS001G022082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082E0LogUp_exact : rup (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK) = q11EdgeS001G022082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogArgument = N3.frac (566520169102758682300000205011965193071761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784850186986340226414875155173552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566520169102758682300000205011965193071761 : Int) * 1 * (784850186986340226414875155173552200000000 : Int) = (566520169102758682300000205011965193071761 : Int) * 98106273373292528301859394396694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK) = N3.frac (566520169102758682300000205011965193071761) (784850186986340226414875155173552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784850186986340226414875155173552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793648932786 : Int)-1) * 784850186986340226414875155173552200000000 < (566520169102758682300000205011965193071761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292364120709131425338588003497177688833535 rfl
  have hInt18 : (566520169102758682300000205011965193071761 : Int) * 1099511627776 ≤ (793648932786 : Int) * 784850186986340226414875155173552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492486066277208801076287151676374511166464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK)) = N3.frac (793648932786) 1099511627776 := root129_rup_cert (793648932786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082E0LogUp = N3.frac (396824466393) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793648932786 : Int) * 549755813888 = (396824466393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082E0LogArgument / pow2z q11EdgeS001G022082E0LogK)) = q11EdgeS001G022082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082E0LogY_exact : logCoordinate q11EdgeS001G022082E0LogDown = q11EdgeS001G022082E0LogY := by
  have hBridge1 : q11EdgeS001G022082E0LogDown = N3.frac (793648932785) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793648932785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305862694991 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082E0LogDown - (1 : Rat)) = N3.frac (-305862694991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793648932785 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893160560561 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082E0LogDown + (1 : Rat)) = N3.frac (1893160560561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305862694991 : Int) * 1099511627776 * (1893160560561 : Int) = (-305862694991 : Int) * 1099511627776 * (1893160560561 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082E0LogDown - (1 : Rat)) / (q11EdgeS001G022082E0LogDown + (1 : Rat))) = N3.frac (-305862694991) (1893160560561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082E0LogDown = ((q11EdgeS001G022082E0LogDown - (1 : Rat)) / (q11EdgeS001G022082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082E0LogDown = N3.frac (-305862694991) (1893160560561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt23 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305862694991 : Int) * 1893160560561 = (-305862694991 : Int) * 1893160560561 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082E0LogDown = q11EdgeS001G022082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082E0LogH0 : Rat := ((10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612 : Rat) / 10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685)
def q11EdgeS001G022082E0LogH1 : Rat := ((1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567 : Rat) / 3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485)
def q11EdgeS001G022082E0LogH2 : Rat := ((172021823558912189931870922131803425913658016916554340027336640930780006112 : Rat) / 844046017844585354545048946563783443406714982514639605951296982729313768285)
def q11EdgeS001G022082E0LogH3 : Rat := ((48076669167043864328353861114666826782817568721277 : Rat) / 329700240619459900586276926045298412816842826527919)
def q11EdgeS001G022082E0LogH4 : Rat := ((1491355328977202026051580 : Rat) / 13141541996233345744993977)
def q11EdgeS001G022082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082E0LogP1 : Rat := ((93551988187157496490081 : Rat) / 3584056908063639748634721)
def q11EdgeS001G022082E0LogP2 : Rat := ((8751974493770055766528128154490681834531386561 : Rat) / 12845463920238697425439360755011626473383486747841)
def q11EdgeS001G022082E0LogP3 : Rat := ((818764614455479967428617895696462192173347002742561754313787713201441 : Rat) / 46038873700613746611548124358024551458548089955343978506434380876144387361)
def q11EdgeS001G022082E0LogP4 : Rat := ((76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721 : Rat) / 165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281)
def q11EdgeS001G022082E0LogP5 : Rat := ((7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401 : Rat) / 591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601)
def q11EdgeS001G022082E0LogP6 : Rat := ((670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481 : Rat) / 2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321)
theorem q11EdgeS001G022082E0LogH6_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 6 0 = q11EdgeS001G022082E0LogH6 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082E0LogH5_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 5 1 = q11EdgeS001G022082E0LogH5 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93551988187157496490081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3584056908063639748634721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH6)) = q11EdgeS001G022082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 5 0 q11EdgeS001G022082E0LogH6 q11EdgeS001G022082E0LogH5 q11EdgeS001G022082E0LogH6_exact hBridge32
theorem q11EdgeS001G022082E0LogH4_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 4 2 = q11EdgeS001G022082E0LogH4 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH4 = N3.frac (1491355328977202026051580) (13141541996233345744993977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39424625988700037234981931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93551988187157496490081 : Int) * (1 : Int) * (39424625988700037234981931 : Int) = (93551988187157496490081 : Int) * 3584056908063639748634721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH5) = N3.frac (93551988187157496490081) (39424625988700037234981931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39424625988700037234981931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13141541996233345744993977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39424625988700037234981931 + (93551988187157496490081 : Int) * 9) * (13141541996233345744993977 : Int) = (1491355328977202026051580 : Int) * 9 * 39424625988700037234981931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH5)) = N3.frac (1491355328977202026051580) (13141541996233345744993977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13141541996233345744993977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13141541996233345744993977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1491355328977202026051580 : Int) * 13141541996233345744993977 = (1491355328977202026051580 : Int) * 13141541996233345744993977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH5)) = q11EdgeS001G022082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 4 1 q11EdgeS001G022082E0LogH5 q11EdgeS001G022082E0LogH4 q11EdgeS001G022082E0LogH5_exact hBridge32
theorem q11EdgeS001G022082E0LogH3_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 3 3 = q11EdgeS001G022082E0LogH3 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH3 = N3.frac (48076669167043864328353861114666826782817568721277) (329700240619459900586276926045298412816842826527919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E0LogH4 = N3.frac (1491355328977202026051580) (13141541996233345744993977) := rfl
  have hInt19 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13141541996233345744993977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47100034374208557226610989435042630402406118075417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93551988187157496490081 : Int) * (1491355328977202026051580 : Int) * (47100034374208557226610989435042630402406118075417 : Int) = (139519256119329585963267382803456625773064377980 : Int) * 3584056908063639748634721 * 13141541996233345744993977 := rfl
  have hBridge23 : ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH4) = N3.frac (139519256119329585963267382803456625773064377980) (47100034374208557226610989435042630402406118075417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47100034374208557226610989435042630402406118075417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329700240619459900586276926045298412816842826527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47100034374208557226610989435042630402406118075417 + (139519256119329585963267382803456625773064377980 : Int) * 7) * (329700240619459900586276926045298412816842826527919 : Int) = (48076669167043864328353861114666826782817568721277 : Int) * 7 * 47100034374208557226610989435042630402406118075417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH4)) = N3.frac (48076669167043864328353861114666826782817568721277) (329700240619459900586276926045298412816842826527919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329700240619459900586276926045298412816842826527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329700240619459900586276926045298412816842826527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48076669167043864328353861114666826782817568721277 : Int) * 329700240619459900586276926045298412816842826527919 = (48076669167043864328353861114666826782817568721277 : Int) * 329700240619459900586276926045298412816842826527919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH4)) = q11EdgeS001G022082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 3 2 q11EdgeS001G022082E0LogH4 q11EdgeS001G022082E0LogH3 q11EdgeS001G022082E0LogH4_exact hBridge32
theorem q11EdgeS001G022082E0LogH2_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 2 4 = q11EdgeS001G022082E0LogH2 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH2 = N3.frac (172021823558912189931870922131803425913658016916554340027336640930780006112) (844046017844585354545048946563783443406714982514639605951296982729313768285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E0LogH3 = N3.frac (48076669167043864328353861114666826782817568721277) (329700240619459900586276926045298412816842826527919) := rfl
  have hInt19 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329700240619459900586276926045298412816842826527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168809203568917070909009789312756688681342996502927921190259396545862753657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93551988187157496490081 : Int) * (48076669167043864328353861114666826782817568721277 : Int) * (168809203568917070909009789312756688681342996502927921190259396545862753657 : Int) = (642523997999023804572226563809347446463004082725283767415448876983450491 : Int) * 3584056908063639748634721 * 329700240619459900586276926045298412816842826527919 := rfl
  have hBridge23 : ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH3) = N3.frac (642523997999023804572226563809347446463004082725283767415448876983450491) (168809203568917070909009789312756688681342996502927921190259396545862753657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168809203568917070909009789312756688681342996502927921190259396545862753657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (844046017844585354545048946563783443406714982514639605951296982729313768285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168809203568917070909009789312756688681342996502927921190259396545862753657 + (642523997999023804572226563809347446463004082725283767415448876983450491 : Int) * 5) * (844046017844585354545048946563783443406714982514639605951296982729313768285 : Int) = (172021823558912189931870922131803425913658016916554340027336640930780006112 : Int) * 5 * 168809203568917070909009789312756688681342996502927921190259396545862753657 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH3)) = N3.frac (172021823558912189931870922131803425913658016916554340027336640930780006112) (844046017844585354545048946563783443406714982514639605951296982729313768285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (844046017844585354545048946563783443406714982514639605951296982729313768285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (844046017844585354545048946563783443406714982514639605951296982729313768285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172021823558912189931870922131803425913658016916554340027336640930780006112 : Int) * 844046017844585354545048946563783443406714982514639605951296982729313768285 = (172021823558912189931870922131803425913658016916554340027336640930780006112 : Int) * 844046017844585354545048946563783443406714982514639605951296982729313768285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH3)) = q11EdgeS001G022082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 2 3 q11EdgeS001G022082E0LogH3 q11EdgeS001G022082E0LogH2 q11EdgeS001G022082E0LogH3_exact hBridge32
theorem q11EdgeS001G022082E0LogH1_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 1 5 = q11EdgeS001G022082E0LogH1 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH1 = N3.frac (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567) (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E0LogH2 = N3.frac (172021823558912189931870922131803425913658016916554340027336640930780006112) (844046017844585354545048946563783443406714982514639605951296982729313768285) := rfl
  have hInt19 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (844046017844585354545048946563783443406714982514639605951296982729313768285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93551988187157496490081 : Int) * (172021823558912189931870922131803425913658016916554340027336640930780006112 : Int) * (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) = (16092983605516644324504550587924025854833968382179390041204702920247404743022814250784211727375072 : Int) * 3584056908063639748634721 * 844046017844585354545048946563783443406714982514639605951296982729313768285 := rfl
  have hBridge23 : ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH2) = N3.frac (16092983605516644324504550587924025854833968382179390041204702920247404743022814250784211727375072) (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 + (16092983605516644324504550587924025854833968382179390041204702920247404743022814250784211727375072 : Int) * 3) * (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) = (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567 : Int) * 3 * 3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH2)) = N3.frac (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567) (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567 : Int) * 3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 = (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567 : Int) * 3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH2)) = q11EdgeS001G022082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 1 4 q11EdgeS001G022082E0LogH2 q11EdgeS001G022082E0LogH1 q11EdgeS001G022082E0LogH2_exact hBridge32
theorem q11EdgeS001G022082E0LogH0_exact : hsum (q11EdgeS001G022082E0LogY ^ 2) 0 6 = q11EdgeS001G022082E0LogH0 := by
  have hBridge1 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt2 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge6 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge8 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082E0LogH0 = N3.frac (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612) (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082E0LogH1 = N3.frac (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567) (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485) := rfl
  have hInt19 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93551988187157496490081 : Int) * (1024462637265347406579364057837964540317179482830706084980455860840510108377833686044624397227249567 : Int) * (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) = (95840516539631995834352169305614989321352225103466279365972167829941668259582912446104478082390041900986137144331927044927 : Int) * 3584056908063639748634721 * 3025108960979492286764578521750121543387036543345580084817753473760788110904432615381520556499623485 := rfl
  have hBridge23 : ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH1) = N3.frac (95840516539631995834352169305614989321352225103466279365972167829941668259582912446104478082390041900986137144331927044927) (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 + (95840516539631995834352169305614989321352225103466279365972167829941668259582912446104478082390041900986137144331927044927 : Int) * 1) * (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) = (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612 : Int) * 1 * 10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH1)) = N3.frac (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612) (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612 : Int) * 10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 = (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612 : Int) * 10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082E0LogY ^ 2) * q11EdgeS001G022082E0LogH1)) = q11EdgeS001G022082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 0 5 q11EdgeS001G022082E0LogH1 q11EdgeS001G022082E0LogH0 q11EdgeS001G022082E0LogH1_exact hBridge32
theorem q11EdgeS001G022082E0LogP0_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082E0LogP0 := by
  have hBridge1 : q11EdgeS001G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082E0LogP1_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082E0LogP1 := by
  have hBridge1 : q11EdgeS001G022082E0LogP1 = N3.frac (93551988187157496490081) (3584056908063639748634721) := rfl
  have hBridge2 : q11EdgeS001G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt4 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge8 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge10 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93551988187157496490081 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1 * 3584056908063639748634721 := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogP0 * (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93551988187157496490081 : Int) * 3584056908063639748634721 = (93551988187157496490081 : Int) * 3584056908063639748634721 := rfl
  have hBridge19 : (q11EdgeS001G022082E0LogP0 * (q11EdgeS001G022082E0LogY ^ 2)) = q11EdgeS001G022082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 0 q11EdgeS001G022082E0LogP0 q11EdgeS001G022082E0LogP1 q11EdgeS001G022082E0LogP0_exact hBridge19
theorem q11EdgeS001G022082E0LogP2_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082E0LogP2 := by
  have hBridge1 : q11EdgeS001G022082E0LogP2 = N3.frac (8751974493770055766528128154490681834531386561) (12845463920238697425439360755011626473383486747841) := rfl
  have hBridge2 : q11EdgeS001G022082E0LogP1 = N3.frac (93551988187157496490081) (3584056908063639748634721) := rfl
  have hBridge3 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt4 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge8 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge10 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge9.trans hBridge8
  have hInt11 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12845463920238697425439360755011626473383486747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93551988187157496490081 : Int) * (93551988187157496490081 : Int) * (12845463920238697425439360755011626473383486747841 : Int) = (8751974493770055766528128154490681834531386561 : Int) * 3584056908063639748634721 * 3584056908063639748634721 := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogP1 * (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (8751974493770055766528128154490681834531386561) (12845463920238697425439360755011626473383486747841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12845463920238697425439360755011626473383486747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12845463920238697425439360755011626473383486747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8751974493770055766528128154490681834531386561 : Int) * 12845463920238697425439360755011626473383486747841 = (8751974493770055766528128154490681834531386561 : Int) * 12845463920238697425439360755011626473383486747841 := rfl
  have hBridge19 : (q11EdgeS001G022082E0LogP1 * (q11EdgeS001G022082E0LogY ^ 2)) = q11EdgeS001G022082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 1 q11EdgeS001G022082E0LogP1 q11EdgeS001G022082E0LogP2 q11EdgeS001G022082E0LogP1_exact hBridge19
theorem q11EdgeS001G022082E0LogP3_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082E0LogP3 := by
  have hBridge1 : q11EdgeS001G022082E0LogP3 = N3.frac (818764614455479967428617895696462192173347002742561754313787713201441) (46038873700613746611548124358024551458548089955343978506434380876144387361) := rfl
  have hBridge2 : q11EdgeS001G022082E0LogP2 = N3.frac (8751974493770055766528128154490681834531386561) (12845463920238697425439360755011626473383486747841) := rfl
  have hBridge3 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt4 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge8 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge10 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge9.trans hBridge8
  have hInt11 : (12845463920238697425439360755011626473383486747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46038873700613746611548124358024551458548089955343978506434380876144387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8751974493770055766528128154490681834531386561 : Int) * (93551988187157496490081 : Int) * (46038873700613746611548124358024551458548089955343978506434380876144387361 : Int) = (818764614455479967428617895696462192173347002742561754313787713201441 : Int) * 12845463920238697425439360755011626473383486747841 * 3584056908063639748634721 := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogP2 * (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (818764614455479967428617895696462192173347002742561754313787713201441) (46038873700613746611548124358024551458548089955343978506434380876144387361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46038873700613746611548124358024551458548089955343978506434380876144387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46038873700613746611548124358024551458548089955343978506434380876144387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818764614455479967428617895696462192173347002742561754313787713201441 : Int) * 46038873700613746611548124358024551458548089955343978506434380876144387361 = (818764614455479967428617895696462192173347002742561754313787713201441 : Int) * 46038873700613746611548124358024551458548089955343978506434380876144387361 := rfl
  have hBridge19 : (q11EdgeS001G022082E0LogP2 * (q11EdgeS001G022082E0LogY ^ 2)) = q11EdgeS001G022082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 2 q11EdgeS001G022082E0LogP2 q11EdgeS001G022082E0LogP3 q11EdgeS001G022082E0LogP2_exact hBridge19
theorem q11EdgeS001G022082E0LogP4_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082E0LogP4 := by
  have hBridge1 : q11EdgeS001G022082E0LogP4 = N3.frac (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721) (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281) := rfl
  have hBridge2 : q11EdgeS001G022082E0LogP3 = N3.frac (818764614455479967428617895696462192173347002742561754313787713201441) (46038873700613746611548124358024551458548089955343978506434380876144387361) := rfl
  have hBridge3 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt4 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge8 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge10 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge9.trans hBridge8
  have hInt11 : (46038873700613746611548124358024551458548089955343978506434380876144387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (818764614455479967428617895696462192173347002742561754313787713201441 : Int) * (93551988187157496490081 : Int) * (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 : Int) = (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721 : Int) * 46038873700613746611548124358024551458548089955343978506434380876144387361 * 3584056908063639748634721 := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogP3 * (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721) (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721 : Int) * 165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 = (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721 : Int) * 165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 := rfl
  have hBridge19 : (q11EdgeS001G022082E0LogP3 * (q11EdgeS001G022082E0LogY ^ 2)) = q11EdgeS001G022082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 3 q11EdgeS001G022082E0LogP3 q11EdgeS001G022082E0LogP4 q11EdgeS001G022082E0LogP3_exact hBridge19
theorem q11EdgeS001G022082E0LogP5_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082E0LogP5 := by
  have hBridge1 : q11EdgeS001G022082E0LogP5 = N3.frac (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401) (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601) := rfl
  have hBridge2 : q11EdgeS001G022082E0LogP4 = N3.frac (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721) (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281) := rfl
  have hBridge3 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt4 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge8 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge10 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge9.trans hBridge8
  have hInt11 : (165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76597057539601623903276467433838444661378179607060414903731479393781763808911237425211406721 : Int) * (93551988187157496490081 : Int) * (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 : Int) = (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401 : Int) * 165005943326154124732613373913642993275656538727940731899150189477861169685696324475355666718161281 * 3584056908063639748634721 := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogP4 * (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401) (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401 : Int) * 591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 = (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401 : Int) * 591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 := rfl
  have hBridge19 : (q11EdgeS001G022082E0LogP4 * (q11EdgeS001G022082E0LogY ^ 2)) = q11EdgeS001G022082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 4 q11EdgeS001G022082E0LogP4 q11EdgeS001G022082E0LogP5 q11EdgeS001G022082E0LogP4_exact hBridge19
theorem q11EdgeS001G022082E0LogP6_exact : (q11EdgeS001G022082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082E0LogP6 := by
  have hBridge1 : q11EdgeS001G022082E0LogP6 = N3.frac (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481) (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321) := rfl
  have hBridge2 : q11EdgeS001G022082E0LogP5 = N3.frac (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401) (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601) := rfl
  have hBridge3 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hInt4 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge8 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge10 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge9.trans hBridge8
  have hInt11 : (591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7165807022115834171798356565389318253684298929862647452737479329580558778621518414391738691025193649124962033234401 : Int) * (93551988187157496490081 : Int) * (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 : Int) = (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481 : Int) * 591390691049660124577128083329443120197117473021115383771841578582571987041263944359468425836384351833817143081215234437601 * 3584056908063639748634721 := rfl
  have hBridge15 : (q11EdgeS001G022082E0LogP5 * (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481) (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481 : Int) * 2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 = (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481 : Int) * 2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 := rfl
  have hBridge19 : (q11EdgeS001G022082E0LogP5 * (q11EdgeS001G022082E0LogY ^ 2)) = q11EdgeS001G022082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0LogY ^ 2) 5 q11EdgeS001G022082E0LogP5 q11EdgeS001G022082E0LogP6 q11EdgeS001G022082E0LogP5_exact hBridge19
def q11EdgeS001G022082E0LogPositive : QI := ⟨((1927951164573 : Rat) / 1099511627776), ((963975582403 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082E0LogPositive_exact : logPos q11EdgeS001G022082E0LogArgument q11EdgeS001G022082E0LogK = q11EdgeS001G022082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082E0LogArgument q11EdgeS001G022082E0LogK q11EdgeS001G022082E0LogDown q11EdgeS001G022082E0LogUp q11EdgeS001G022082E0LogY q11EdgeS001G022082E0LogH0 q11EdgeS001G022082E0LogP6 q11EdgeS001G022082E0LogPositive
    q11EdgeS001G022082E0LogDown_exact q11EdgeS001G022082E0LogUp_exact q11EdgeS001G022082E0LogY_exact q11EdgeS001G022082E0LogH0_exact q11EdgeS001G022082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0LogDown = N3.frac (793648932785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082E0LogUp = N3.frac (396824466393) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082E0LogY = N3.frac (-305862694991) (1893160560561) := rfl
  have hBridge7 : q11EdgeS001G022082E0LogH0 = N3.frac (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612) (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685) := rfl
  have hBridge8 : q11EdgeS001G022082E0LogP6 = N3.frac (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481) (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793648932785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793648932784 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893160560561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893160560560 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305862694991 : Int) * 1 < (0 : Int) * 1893160560561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305862694990 rfl
  have hBridge16 : q11EdgeS001G022082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082E0LogY) = N3.frac (305862694991) (1893160560561) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305862694991) (1893160560561))
  have hInt18 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305862694991 : Int) * (10938003185783400946415033697012072192935172563823914981849734441843761430682755225703025618416103158854300426966611225067612 : Int) * (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) = (-3345527132223854671064002186566190545192603190924825588725020626580006030149089350482715888271463712999444512501969680473731862508731492 : Int) * 1893160560561 * 10842162669243768950580681527706457203613820338720448702483762274013819762423172313256921140333713116953314289822279298022685 := rfl
  have hBridge22 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0) = N3.frac (-3345527132223854671064002186566190545192603190924825588725020626580006030149089350482715888271463712999444512501969680473731862508731492) (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3345527132223854671064002186566190545192603190924825588725020626580006030149089350482715888271463712999444512501969680473731862508731492 : Int) * (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) = (-6691054264447709342128004373132381090385206381849651177450041253160012060298178700965431776542927425998889025003939360947463725017462984 : Int) * 1 * 20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) = N3.frac (-6691054264447709342128004373132381090385206381849651177450041253160012060298178700965431776542927425998889025003939360947463725017462984) (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4012701269454036207967932745411340438209207706962233766862950676260843908439825479859364047025341538446509562956767883443481560092819802532323836782120461124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305862694991 : Int) * (670375493884430755640311808575587075039389942704131877459154858422309582851987665852746510262985166502725264355248697531217790429444476481 : Int) * (4012701269454036207967932745411340438209207706962233766862950676260843908439825479859364047025341538446509562956767883443481560092819802532323836782120461124081 : Int) = (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * 1893160560561 * 2119577891621064095466110802485158616454081276197457954076635086896090643622492657879554424034119697995065147766197039065004090924729864182016544321 := rfl
  have hBridge32 : ((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) = N3.frac (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671) (4012701269454036207967932745411340438209207706962233766862950676260843908439825479859364047025341538446509562956767883443481560092819802532323836782120461124081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893160560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305862694991 : Int) * (-305862694991 : Int) * (3584056908063639748634721 : Int) = (93551988187157496490081 : Int) * 1893160560561 * 1893160560561 := rfl
  have hBridge37 : (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) = N3.frac (93551988187157496490081) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082E0LogY ^ 2) = (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogY) := pow_two q11EdgeS001G022082E0LogY
  have hBridge39 : (q11EdgeS001G022082E0LogY ^ 2) = N3.frac (93551988187157496490081) (3584056908063639748634721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3584056908063639748634721 - (93551988187157496490081 : Int) * 1) * (3584056908063639748634721 : Int) = (3490504919876482252144640 : Int) * 1 * 3584056908063639748634721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2)) = N3.frac (3490504919876482252144640) (3584056908063639748634721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4012701269454036207967932745411340438209207706962233766862950676260843908439825479859364047025341538446509562956767883443481560092819802532323836782120461124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3584056908063639748634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3907960694349336943588548698582046444035161108726895290825667145569100375085178727383907635326096794789722401440112410904315612226202985629445486607313445847040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3490504919876482252144640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * 3584056908063639748634721 * (3907960694349336943588548698582046444035161108726895290825667145569100375085178727383907635326096794789722401440112410904315612226202985629445486607313445847040 : Int) = (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * 4012701269454036207967932745411340438209207706962233766862950676260843908439825479859364047025341538446509562956767883443481560092819802532323836782120461124081 * (3490504919876482252144640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))) = N3.frac (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671) (3907960694349336943588548698582046444035161108726895290825667145569100375085178727383907635326096794789722401440112410904315612226202985629445486607313445847040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3907960694349336943588548698582046444035161108726895290825667145569100375085178727383907635326096794789722401440112410904315612226202985629445486607313445847040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * (1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 : Int) = (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * 1 * 3907960694349336943588548698582046444035161108726895290825667145569100375085178727383907635326096794789722401440112410904315612226202985629445486607313445847040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2)))) = N3.frac (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671) (1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G022082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G022082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396824466393 : Int) * 1099511627776 - (793648932785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G022082E0LogUp - q11EdgeS001G022082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793648932785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793648932785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793648932785 : Int) = (1 : Int) * 1099511627776 * (793648932785 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082E0LogUp - q11EdgeS001G022082E0LogDown) / q11EdgeS001G022082E0LogDown) = N3.frac (1) (793648932785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6691054264447709342128004373132381090385206381849651177450041253160012060298178700965431776542927425998889025003939360947463725017462984 : Int) * 1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 - (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * 20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285) * (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 : Int) = (-7006547351020045383741114660570274597309331656345674886301849789519389489326569542388545801338181483692320861215765372357808549455978165617497726389101280275109 : Int) * 20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 * 1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) = N3.frac (-7006547351020045383741114660570274597309331656345674886301849789519389489326569542388545801338181483692320861215765372357808549455978165617497726389101280275109) (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7006547351020045383741114660570274597309331656345674886301849789519389489326569542388545801338181483692320861215765372357808549455978165617497726389101280275109 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720) * (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 : Int) = (3594257317536438438901292509963138971602378758047505524390633990936972846802388926144595641790652478930104644889154988106897127355972659126207451145936491734542778195625994347 : Int) * 21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogK : Rat) * L2.lo)) = N3.frac (3594257317536438438901292509963138971602378758047505524390633990936972846802388926144595641790652478930104644889154988106897127355972659126207451145936491734542778195625994347) (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6691054264447709342128004373132381090385206381849651177450041253160012060298178700965431776542927425998889025003939360947463725017462984 : Int) * 1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 + (205042855215414630016072343610490367701534755356026854190729670522258663409633947338812631788207083179180407701759276642940881734914134815477776006671 : Int) * 20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285) * (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 : Int) = (-7006547346509102569001992800216683037878543566911910268469258997323336737836878947376598959884303584351765031273796402919104463311278767449386760448590208128347 : Int) * 20525954756599081660437689747450174372252896627418747559067604499672267104889872740261367917647143671097895033386757892911331913494326285 * 1953980347174668471794274349291023222017580554363447645412833572784550187542589363691953817663048397394861200720056205452157806113101492814722743303656722923520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) = N3.frac (-7006547346509102569001992800216683037878543566911910268469258997323336737836878947376598959884303584351765031273796402919104463311278767449386760448590208128347) (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793648932785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4298756763784270637947403568440251088438677219599584819908233860126010412593696600122298398858706474268694641584123651994747173448823284192390035268044790431744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7006547346509102569001992800216683037878543566911910268469258997323336737836878947376598959884303584351765031273796402919104463311278767449386760448590208128347 : Int) * 793648932785 + (1 : Int) * 21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720) * (4298756763784270637947403568440251088438677219599584819908233860126010412593696600122298398858706474268694641584123651994747173448823284192390035268044790431744 : Int) = (-1401309469296404067578138211366305905218547159565704256572457180011423431919632516724194578479453772960556053985845892679851390253376196423355184846415446531551 : Int) * 21493783818921353189737017842201255442193386097997924099541169300630052062968483000611491994293532371343473207920618259973735867244116420961950176340223952158720 * 793648932785 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogUp - q11EdgeS001G022082E0LogDown) / q11EdgeS001G022082E0LogDown)) = N3.frac (-1401309469296404067578138211366305905218547159565704256572457180011423431919632516724194578479453772960556053985845892679851390253376196423355184846415446531551) (4298756763784270637947403568440251088438677219599584819908233860126010412593696600122298398858706474268694641584123651994747173448823284192390035268044790431744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4298756763784270637947403568440251088438677219599584819908233860126010412593696600122298398858706474268694641584123651994747173448823284192390035268044790431744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1401309469296404067578138211366305905218547159565704256572457180011423431919632516724194578479453772960556053985845892679851390253376196423355184846415446531551 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4298756763784270637947403568440251088438677219599584819908233860126010412593696600122298398858706474268694641584123651994747173448823284192390035268044790431744) * (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 : Int) = (3594257317969218232251026335188540767064587211420819177360580284553865289698948685920659853171593685661078371855003577629505123134329119533525853413273947186530984155806341013 : Int) * 4298756763784270637947403568440251088438677219599584819908233860126010412593696600122298398858706474268694641584123651994747173448823284192390035268044790431744 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogUp - q11EdgeS001G022082E0LogDown) / q11EdgeS001G022082E0LogDown)) + ((q11EdgeS001G022082E0LogK : Rat) * L2.hi)) = N3.frac (3594257317969218232251026335188540767064587211420819177360580284553865289698948685920659853171593685661078371855003577629505123134329119533525853413273947186530984155806341013) (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927951164573 : Int) * 2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 ≤ (3594257317536438438901292509963138971602378758047505524390633990936972846802388926144595641790652478930104644889154988106897127355972659126207451145936491734542778195625994347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247158440872694530533115674466403178313245021664470056096174355806748730950519618350327052601712788877665602102484519800749048354004841769857075546872284978057207768544182272 rfl
  have hInt115 : (3594257317536438438901292509963138971602378758047505524390633990936972846802388926144595641790652478930104644889154988106897127355972659126207451145936491734542778195625994347 : Int) * 1099511627776 < ((1927951164573 : Int)+1) * 2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802648518176659373212251169920770993343686483347844177639975365398967598907161942224346790237865112136993631746146219408782341573298131115460743699441187021942792231455817727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogK : Rat) * L2.lo))) = N3.frac (1927951164573) 1099511627776 := root129_rdn_cert (1927951164573 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927951164806 : Int)-1) * 2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 < (3594257317969218232251026335188540767064587211420819177360580284553865289698948685920659853171593685661078371855003577629505123134329119533525853413273947186530984155806341013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538358995949326691516626008927822214224628634797993931316887455990110065808287863182406549546290007186291576376529214203114477636067592455897771911584931809895209026178777087 rfl
  have hInt119 : (3594257317969218232251026335188540767064587211420819177360580284553865289698948685920659853171593685661078371855003577629505123134329119533525853413273947186530984155806341013 : Int) * 1099511627776 ≤ (1927951164806 : Int) * 2049806959049353903745366844387174171656931505012314233736149721205716329857681560574673842839577901014659233848630739209531389927302972885317819246313472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511447963100027212228740835459351957432302870214320302419262265215606264049393697392267293293287893828367657472101525006416912291235380429420047334728540190104790973821222912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogUp - q11EdgeS001G022082E0LogDown) / q11EdgeS001G022082E0LogDown)) + ((q11EdgeS001G022082E0LogK : Rat) * L2.hi))) = N3.frac (1927951164806) 1099511627776 := root129_rup_cert (1927951164806 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082E0LogPositive.lo = N3.frac (1927951164573) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082E0LogPositive.hi = N3.frac (963975582403) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927951164573 : Int) * 1099511627776 = (1927951164573 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogK : Rat) * L2.lo))) = q11EdgeS001G022082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927951164806 : Int) * 549755813888 = (963975582403 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082E0LogY * q11EdgeS001G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082E0LogY) * q11EdgeS001G022082E0LogP6) / ((1 : Rat) - (q11EdgeS001G022082E0LogY ^ 2))))) + ((q11EdgeS001G022082E0LogUp - q11EdgeS001G022082E0LogDown) / q11EdgeS001G022082E0LogDown)) + ((q11EdgeS001G022082E0LogK : Rat) * L2.hi))) = q11EdgeS001G022082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082E0LogValue : QI := ⟨((1927951164573 : Rat) / 1099511627776), ((963975582403 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082E0LogValue_exact : logI q11EdgeS001G022082E0LogArgument = q11EdgeS001G022082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082E0LogArgument q11EdgeS001G022082E0LogK q11EdgeS001G022082E0LogPositive q11EdgeS001G022082E0LogValue q11EdgeS001G022082E0LogK_exact q11EdgeS001G022082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0LogArgument = N3.frac (566520169102758682300000205011965193071761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (566520169102758682300000205011965193071761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566520169102758682300000205011965193071760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082E0LogPositive.lo = N3.frac (1927951164573) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082E0LogPositive.hi = N3.frac (963975582403) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G022082E0LogValue.lo = N3.frac (1927951164573) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082E0LogValue.hi = N3.frac (963975582403) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1927951164573 : Int) * 1099511627776 = (1927951164573 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082E0LogPositive.lo = q11EdgeS001G022082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963975582403 : Int) * 549755813888 = (963975582403 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G022082E0LogPositive.hi = q11EdgeS001G022082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082E0AtanMagnitude : Rat := ((15997701589180918823 : Rat) / 730449887500000000)
def q11EdgeS001G022082E0AtanReduced : Rat := ((730449887500000000 : Rat) / 15997701589180918823)
def q11EdgeS001G022082E0AtanRatio : Rat := ((730449887500000000 : Rat) / 15997701589180918823)
def q11EdgeS001G022082E0AtanDown : Rat := ((50203345795 : Rat) / 1099511627776)
def q11EdgeS001G022082E0AtanUp : Rat := ((12550836449 : Rat) / 274877906944)
def q11EdgeS001G022082E0AtanIndex : Nat := 0
theorem q11EdgeS001G022082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082E0AtanArgument = q11EdgeS001G022082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082E0AtanArgument = N3.frac (15997701589180918823) (730449887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (730449887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730449887499999999 rfl
  have hInt5 : (0 : Int) * 730449887500000000 ≤ (15997701589180918823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15997701589180918823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082E0AtanMagnitude = N3.frac (15997701589180918823) (730449887500000000) := rfl
  have hInt8 : (730449887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (730449887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15997701589180918823 : Int) * 730449887500000000 = (15997701589180918823 : Int) * 730449887500000000 := rfl
  have hBridge11 : q11EdgeS001G022082E0AtanArgument = q11EdgeS001G022082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082E0AtanMagnitude = q11EdgeS001G022082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G022082E0AtanMagnitude = N3.frac (15997701589180918823) (730449887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (730449887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730449887499999999 rfl
  have hInt5 : (1 : Int) * 730449887500000000 < (15997701589180918823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15267251701680918822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (730449887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 730449887500000000 * (15997701589180918823 : Int) = (730449887500000000 : Int) * 1 * (15997701589180918823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082E0AtanMagnitude) = N3.frac (730449887500000000) (15997701589180918823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082E0AtanReduced = N3.frac (730449887500000000) (15997701589180918823) := rfl
  have hInt14 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (730449887500000000 : Int) * 15997701589180918823 = (730449887500000000 : Int) * 15997701589180918823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082E0AtanMagnitude) = q11EdgeS001G022082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082E0AtanIndex_exact : atIdx q11EdgeS001G022082E0AtanReduced = q11EdgeS001G022082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G022082E0AtanReduced = N3.frac (730449887500000000) (15997701589180918823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15997701589180918823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15997701589180918822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (730449887500000000 : Int) * 8 < (1 : Int) * 15997701589180918823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10154102489180918822 rfl
  have hBridge13 : q11EdgeS001G022082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082E0AtanIndex]
theorem q11EdgeS001G022082E0AtanRatio_exact : (q11EdgeS001G022082E0AtanReduced - (q11EdgeS001G022082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082E0AtanReduced * ((q11EdgeS001G022082E0AtanIndex : Rat) / 4)) = q11EdgeS001G022082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G022082E0AtanReduced = N3.frac (730449887500000000) (15997701589180918823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((730449887500000000 : Int) * 1 - (0 : Int) * 15997701589180918823) * (15997701589180918823 : Int) = (730449887500000000 : Int) * 15997701589180918823 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082E0AtanReduced - ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (730449887500000000) (15997701589180918823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (730449887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15997701589180918823 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082E0AtanReduced * ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082E0AtanReduced * ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (730449887500000000 : Int) * 1 * (15997701589180918823 : Int) = (730449887500000000 : Int) * 15997701589180918823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082E0AtanReduced - ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082E0AtanReduced * ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (730449887500000000) (15997701589180918823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082E0AtanRatio = N3.frac (730449887500000000) (15997701589180918823) := rfl
  have hInt35 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15997701589180918823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (730449887500000000 : Int) * 15997701589180918823 = (730449887500000000 : Int) * 15997701589180918823 := rfl
  have hBridge38 : ((q11EdgeS001G022082E0AtanReduced - ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082E0AtanReduced * ((q11EdgeS001G022082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082E0AtanDown_exact : rdn q11EdgeS001G022082E0AtanRatio = q11EdgeS001G022082E0AtanDown := by
  have hBridge1 : q11EdgeS001G022082E0AtanRatio = N3.frac (730449887500000000) (15997701589180918823) := rfl
  have hInt2 : 0 < (15997701589180918823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50203345795 : Int) * 15997701589180918823 ≤ (730449887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7050376713106600715 rfl
  have hInt4 : (730449887500000000 : Int) * 1099511627776 < ((50203345795 : Int)+1) * 15997701589180918823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8947324876074318107 rfl
  have hBridge5 : (rdn q11EdgeS001G022082E0AtanRatio) = N3.frac (50203345795) 1099511627776 := root129_rdn_cert (50203345795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50203345795 : Int) * 1099511627776 = (50203345795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082E0AtanRatio) = q11EdgeS001G022082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082E0AtanUp_exact : rup q11EdgeS001G022082E0AtanRatio = q11EdgeS001G022082E0AtanUp := by
  have hBridge1 : q11EdgeS001G022082E0AtanRatio = N3.frac (730449887500000000) (15997701589180918823) := rfl
  have hInt2 : 0 < (15997701589180918823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50203345796 : Int)-1) * 15997701589180918823 < (730449887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7050376713106600714 rfl
  have hInt4 : (730449887500000000 : Int) * 1099511627776 ≤ (50203345796 : Int) * 15997701589180918823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8947324876074318108 rfl
  have hBridge5 : (rup q11EdgeS001G022082E0AtanRatio) = N3.frac (50203345796) 1099511627776 := root129_rup_cert (50203345796 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082E0AtanUp = N3.frac (12550836449) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50203345796 : Int) * 274877906944 = (12550836449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082E0AtanRatio) = q11EdgeS001G022082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082E0AtanH0 : Rat := ((1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G022082E0AtanH1 : Rat := ((492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G022082E0AtanH2 : Rat := ((1222604618331972727384760029265298224459608281132983453712889628689109264893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G022082E0AtanH3 : Rat := ((144454447330082968468496443289009822230208759241199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G022082E0AtanH4 : Rat := ((13275500632399809824129711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G022082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082E0AtanP1 : Rat := ((2520375929012344182025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G022082E0AtanP2 : Rat := ((6352294823544836999478161331279866333100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G022082E0AtanP3 : Rat := ((16010170967252123509291646104206883121769946181089088397641265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G022082E0AtanP4 : Rat := ((40351649525234531831624803208496131714547560113955441857802043578266939988526375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G022082E0AtanP5 : Rat := ((101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G022082E0AtanP6 : Rat := ((256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G022082E0AtanH6_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 6 0 = q11EdgeS001G022082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082E0AtanH5_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 5 1 = q11EdgeS001G022082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2520375929012344182025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH6)) = q11EdgeS001G022082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E0AtanDown ^ 2) 5 0 q11EdgeS001G022082E0AtanH6 q11EdgeS001G022082E0AtanH5 q11EdgeS001G022082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_646f0f602b292320 : q11EdgeS001G022082E0AtanH4 = N3.frac (13275500632399809824129711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanH4_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 4 2 = q11EdgeS001G022082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH4 = N3.frac (13275500632399809824129711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_646f0f602b292320
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2520375929012344182025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2520375929012344182025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH5) = N3.frac (-2520375929012344182025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2520375929012344182025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275500632399809824129711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH5)) = N3.frac (13275500632399809824129711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275500632399809824129711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275500632399809824129711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH5)) = q11EdgeS001G022082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E0AtanDown ^ 2) 4 1 q11EdgeS001G022082E0AtanH5 q11EdgeS001G022082E0AtanH4 q11EdgeS001G022082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c0a6a2dfc47e653 : q11EdgeS001G022082E0AtanH3 = N3.frac (144454447330082968468496443289009822230208759241199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanH3_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 3 3 = q11EdgeS001G022082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH3 = N3.frac (144454447330082968468496443289009822230208759241199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c0a6a2dfc47e653
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E0AtanH4 = N3.frac (13275500632399809824129711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_646f0f602b292320
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2520375929012344182025 : Int) * (13275500632399809824129711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-33459252239488633381193592843170959389794644775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH4) = N3.frac (-33459252239488633381193592843170959389794644775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-33459252239488633381193592843170959389794644775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144454447330082968468496443289009822230208759241199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH4)) = N3.frac (144454447330082968468496443289009822230208759241199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144454447330082968468496443289009822230208759241199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144454447330082968468496443289009822230208759241199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH4)) = q11EdgeS001G022082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E0AtanDown ^ 2) 3 2 q11EdgeS001G022082E0AtanH4 q11EdgeS001G022082E0AtanH3 q11EdgeS001G022082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a18c7dc32ce2501 : q11EdgeS001G022082E0AtanH2 = N3.frac (1222604618331972727384760029265298224459608281132983453712889628689109264893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanH2_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 2 4 = q11EdgeS001G022082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH2 = N3.frac (1222604618331972727384760029265298224459608281132983453712889628689109264893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a18c7dc32ce2501
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E0AtanH3 = N3.frac (144454447330082968468496443289009822230208759241199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c0a6a2dfc47e653
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2520375929012344182025 : Int) * (144454447330082968468496443289009822230208759241199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-364079511889522603293027749908861401767611880364096853076693761335247975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH3) = N3.frac (-364079511889522603293027749908861401767611880364096853076693761335247975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-364079511889522603293027749908861401767611880364096853076693761335247975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222604618331972727384760029265298224459608281132983453712889628689109264893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH3)) = N3.frac (1222604618331972727384760029265298224459608281132983453712889628689109264893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222604618331972727384760029265298224459608281132983453712889628689109264893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222604618331972727384760029265298224459608281132983453712889628689109264893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH3)) = q11EdgeS001G022082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E0AtanDown ^ 2) 2 3 q11EdgeS001G022082E0AtanH3 q11EdgeS001G022082E0AtanH2 q11EdgeS001G022082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34911515c9ce8baf : q11EdgeS001G022082E0AtanH1 = N3.frac (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanH1_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 1 5 = q11EdgeS001G022082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH1 = N3.frac (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34911515c9ce8baf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E0AtanH2 = N3.frac (1222604618331972727384760029265298224459608281132983453712889628689109264893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a18c7dc32ce2501
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2520375929012344182025 : Int) * (1222604618331972727384760029265298224459608281132983453712889628689109264893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-616284650148645649427664764485153275989326182567055011315151123633144777470494997499590626829665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH2) = N3.frac (-616284650148645649427664764485153275989326182567055011315151123633144777470494997499590626829665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-616284650148645649427664764485153275989326182567055011315151123633144777470494997499590626829665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH2)) = N3.frac (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH2)) = q11EdgeS001G022082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E0AtanDown ^ 2) 1 4 q11EdgeS001G022082E0AtanH2 q11EdgeS001G022082E0AtanH1 q11EdgeS001G022082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9f6306a519ba14bc : q11EdgeS001G022082E0AtanH0 = N3.frac (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanH0_exact : hsum (-q11EdgeS001G022082E0AtanDown ^ 2) 0 6 = q11EdgeS001G022082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge8 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (-2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082E0AtanH0 = N3.frac (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f6306a519ba14bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082E0AtanH1 = N3.frac (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34911515c9ce8baf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2520375929012344182025 : Int) * (492796720647581583383822349360681385197235418481819734846451460283299611877857472057804651455519391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1242032992616385087245289040282217520810260459484723998356675403525109694723058569143913064814813779208597851553421146775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH1) = N3.frac (-1242032992616385087245289040282217520810260459484723998356675403525109694723058569143913064814813779208597851553421146775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1242032992616385087245289040282217520810260459484723998356675403525109694723058569143913064814813779208597851553421146775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH1)) = N3.frac (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082E0AtanDown ^ 2)) * q11EdgeS001G022082E0AtanH1)) = q11EdgeS001G022082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082E0AtanDown ^ 2) 0 5 q11EdgeS001G022082E0AtanH1 q11EdgeS001G022082E0AtanH0 q11EdgeS001G022082E0AtanH1_exact hBridge33
theorem q11EdgeS001G022082E0AtanP0_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_36393f9029d9b87e : q11EdgeS001G022082E0AtanP1 = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanP1_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP1 = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_36393f9029d9b87e
  have hBridge2 : q11EdgeS001G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge10 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2520375929012344182025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0AtanP0 * (q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2520375929012344182025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2520375929012344182025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E0AtanP0 * (q11EdgeS001G022082E0AtanDown ^ 2)) = q11EdgeS001G022082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0AtanDown ^ 2) 0 q11EdgeS001G022082E0AtanP0 q11EdgeS001G022082E0AtanP1 q11EdgeS001G022082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f14766b4e0f4d5a : q11EdgeS001G022082E0AtanP2 = N3.frac (6352294823544836999478161331279866333100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanP2_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP2 = N3.frac (6352294823544836999478161331279866333100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f14766b4e0f4d5a
  have hBridge2 : q11EdgeS001G022082E0AtanP1 = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_36393f9029d9b87e
  have hBridge3 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge10 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2520375929012344182025 : Int) * (2520375929012344182025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6352294823544836999478161331279866333100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0AtanP1 * (q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (6352294823544836999478161331279866333100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6352294823544836999478161331279866333100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6352294823544836999478161331279866333100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E0AtanP1 * (q11EdgeS001G022082E0AtanDown ^ 2)) = q11EdgeS001G022082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0AtanDown ^ 2) 1 q11EdgeS001G022082E0AtanP1 q11EdgeS001G022082E0AtanP2 q11EdgeS001G022082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a677e59f4fd45530 : q11EdgeS001G022082E0AtanP3 = N3.frac (16010170967252123509291646104206883121769946181089088397641265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanP3_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP3 = N3.frac (16010170967252123509291646104206883121769946181089088397641265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a677e59f4fd45530
  have hBridge2 : q11EdgeS001G022082E0AtanP2 = N3.frac (6352294823544836999478161331279866333100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f14766b4e0f4d5a
  have hBridge3 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge10 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6352294823544836999478161331279866333100625 : Int) * (2520375929012344182025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16010170967252123509291646104206883121769946181089088397641265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0AtanP2 * (q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (16010170967252123509291646104206883121769946181089088397641265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16010170967252123509291646104206883121769946181089088397641265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16010170967252123509291646104206883121769946181089088397641265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E0AtanP2 * (q11EdgeS001G022082E0AtanDown ^ 2)) = q11EdgeS001G022082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0AtanDown ^ 2) 2 q11EdgeS001G022082E0AtanP2 q11EdgeS001G022082E0AtanP3 q11EdgeS001G022082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87229cd2f23e2a39 : q11EdgeS001G022082E0AtanP4 = N3.frac (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanP4_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP4 = N3.frac (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87229cd2f23e2a39
  have hBridge2 : q11EdgeS001G022082E0AtanP3 = N3.frac (16010170967252123509291646104206883121769946181089088397641265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a677e59f4fd45530
  have hBridge3 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge10 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16010170967252123509291646104206883121769946181089088397641265625 : Int) * (2520375929012344182025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0AtanP3 * (q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E0AtanP3 * (q11EdgeS001G022082E0AtanDown ^ 2)) = q11EdgeS001G022082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0AtanDown ^ 2) 3 q11EdgeS001G022082E0AtanP3 q11EdgeS001G022082E0AtanP4 q11EdgeS001G022082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fd21eb0f43ae9f0 : q11EdgeS001G022082E0AtanP5 = N3.frac (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanP5_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP5 = N3.frac (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fd21eb0f43ae9f0
  have hBridge2 : q11EdgeS001G022082E0AtanP4 = N3.frac (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87229cd2f23e2a39
  have hBridge3 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge10 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40351649525234531831624803208496131714547560113955441857802043578266939988526375390625 : Int) * (2520375929012344182025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0AtanP4 * (q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E0AtanP4 * (q11EdgeS001G022082E0AtanDown ^ 2)) = q11EdgeS001G022082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0AtanDown ^ 2) 4 q11EdgeS001G022082E0AtanP4 q11EdgeS001G022082E0AtanP5 q11EdgeS001G022082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_42d9e2ec208ce085 : q11EdgeS001G022082E0AtanP6 = N3.frac (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanP6_exact : (q11EdgeS001G022082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G022082E0AtanP6 = N3.frac (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42d9e2ec208ce085
  have hBridge2 : q11EdgeS001G022082E0AtanP5 = N3.frac (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fd21eb0f43ae9f0
  have hBridge3 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50203345795 : Int) * (50203345795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520375929012344182025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082E0AtanDown ^ 2) = (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanDown) := pow_two q11EdgeS001G022082E0AtanDown
  have hBridge10 : (q11EdgeS001G022082E0AtanDown ^ 2) = N3.frac (2520375929012344182025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101701326159343500214759934857800851885269649913286543059529607198705035675916522157407343254960355478515625 : Int) * (2520375929012344182025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082E0AtanP5 * (q11EdgeS001G022082E0AtanDown ^ 2)) = N3.frac (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082E0AtanP5 * (q11EdgeS001G022082E0AtanDown ^ 2)) = q11EdgeS001G022082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082E0AtanDown ^ 2) 5 q11EdgeS001G022082E0AtanP5 q11EdgeS001G022082E0AtanP6 q11EdgeS001G022082E0AtanP5_exact hBridge19
def q11EdgeS001G022082E0AtanSeries : QI := ⟨((1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Rat) / (9009 * 2 ^ 520)), ((1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G022082E0AtanShifted : QI := ⟨((1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Rat) / (9009 * 2 ^ 520)), ((1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G022082E0AtanPositive : QI := ⟨((4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G022082E0AtanValue : QI := ⟨((1676940324887 : Rat) / 1099511627776), ((1676940324889 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66376a1cf9524094 : q11EdgeS001G022082E0AtanSeries.lo = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_759bb353dbc13de7 : q11EdgeS001G022082E0AtanSeries.hi = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanSeries_exact : atser q11EdgeS001G022082E0AtanRatio = q11EdgeS001G022082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082E0AtanRatio q11EdgeS001G022082E0AtanDown q11EdgeS001G022082E0AtanUp q11EdgeS001G022082E0AtanH0 q11EdgeS001G022082E0AtanP6 q11EdgeS001G022082E0AtanSeries
    q11EdgeS001G022082E0AtanDown_exact q11EdgeS001G022082E0AtanUp_exact q11EdgeS001G022082E0AtanH0_exact q11EdgeS001G022082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0AtanDown = N3.frac (50203345795) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082E0AtanUp = N3.frac (12550836449) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G022082E0AtanH0 = N3.frac (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f6306a519ba14bc
  have hBridge7 : q11EdgeS001G022082E0AtanP6 = N3.frac (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42d9e2ec208ce085
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50203345795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50203345795 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (50203345795 : Int) * (1788257132521611267544306697157805011389675853971167170393290258679143692362947889309200316758320703405872300325560591762793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (89776491194357590775095089600947628669979810389876429415006037004274050742190173532555167177141507716592641326856209465492325594005435 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanH0) = N3.frac (89776491194357590775095089600947628669979810389876429415006037004274050742190173532555167177141507716592641326856209465492325594005435) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50203345795 : Int) * (256325574400642796066182100650360928194889731522576173381598070599951125770803812763592249445858571744544944512576127851806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) = N3.frac (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) / (13 : Rat)) = N3.frac (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((89776491194357590775095089600947628669979810389876429415006037004274050742190173532555167177141507716592641326856209465492325594005435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanH0) - ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) / (13 : Rat))) = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((89776491194357590775095089600947628669979810389876429415006037004274050742190173532555167177141507716592641326856209465492325594005435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12868401447737470161186205704389564069725214343522603481504242428034169477171199727275056285312335007956206254283947072806379294774169921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1410930536590435769784690669282332708168602200069020459974242168959382220421569643761309019789564832287482496163043280540820614247442209489481965273529692724655 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanH0) + ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) / (13 : Rat))) = N3.frac (1410930536590435769784690669282332708168602200069020459974242168959382220421569643761309019789564832287482496163043280540820614247442209489481965273529692724655) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12550836449 : Int) * 1099511627776 - (50203345795 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G022082E0AtanUp - q11EdgeS001G022082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1410930536590435769784690669282332708168602200069020459974242168959382220421569643761309019789564832287482496163043280540820614247442209489481965273529692724655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanH0) + ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G022082E0AtanUp - q11EdgeS001G022082E0AtanDown)) = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082E0AtanSeries.lo = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66376a1cf9524094
  have hBridge52 : q11EdgeS001G022082E0AtanSeries.hi = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_759bb353dbc13de7
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanH0) - ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) / (13 : Rat))) = q11EdgeS001G022082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanH0) + ((q11EdgeS001G022082E0AtanDown * q11EdgeS001G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G022082E0AtanUp - q11EdgeS001G022082E0AtanDown)) = q11EdgeS001G022082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_630fc3d1b9a3ec2b : q11EdgeS001G022082E0AtanShifted.lo = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8284dac4bd5ef80 : q11EdgeS001G022082E0AtanShifted.hi = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanShifted_exact : atanS q11EdgeS001G022082E0AtanReduced = q11EdgeS001G022082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082E0AtanReduced q11EdgeS001G022082E0AtanRatio q11EdgeS001G022082E0AtanIndex q11EdgeS001G022082E0AtanSeries q11EdgeS001G022082E0AtanShifted
    q11EdgeS001G022082E0AtanIndex_exact q11EdgeS001G022082E0AtanRatio_exact q11EdgeS001G022082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0AtanSeries.lo = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66376a1cf9524094
  have hBridge5 : q11EdgeS001G022082E0AtanSeries.hi = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_759bb353dbc13de7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082E0AtanSeries.lo) = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082E0AtanSeries.hi) = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082E0AtanShifted.lo = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_630fc3d1b9a3ec2b
  have hBridge17 : q11EdgeS001G022082E0AtanShifted.hi = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8284dac4bd5ef80
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082E0AtanSeries.lo) = q11EdgeS001G022082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082E0AtanSeries.hi) = q11EdgeS001G022082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4d669791bd2b242b : q11EdgeS001G022082E0AtanPositive.lo = N3.frac (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e633ecfad8bcd815 : q11EdgeS001G022082E0AtanPositive.hi = N3.frac (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082E0AtanPositive_exact : atanP q11EdgeS001G022082E0AtanMagnitude = q11EdgeS001G022082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082E0AtanMagnitude q11EdgeS001G022082E0AtanReduced q11EdgeS001G022082E0AtanShifted q11EdgeS001G022082E0AtanPositive
    q11EdgeS001G022082E0AtanReduced_exact q11EdgeS001G022082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0AtanMagnitude = N3.frac (15997701589180918823) (730449887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (730449887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730449887499999999 rfl
  have hInt7 : (1 : Int) * 730449887500000000 < (15997701589180918823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15267251701680918822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082E0AtanShifted.lo = N3.frac (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_630fc3d1b9a3ec2b
  have hBridge24 : q11EdgeS001G022082E0AtanShifted.hi = N3.frac (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8284dac4bd5ef80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1410930536618559602474487443294849517611808835317509580641510894057472365470834617756336288261228669969981495331222161363293366513107300302376673435854060920239 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082E0AtanShifted.hi) = N3.frac (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1410930536590435751949086262718199064764521093785084659335095088837053795056689638505950124430282010284254484720146959513518745809891566579840262716530181005905 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082E0AtanShifted.lo) = N3.frac (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082E0AtanPositive.lo = N3.frac (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d669791bd2b242b
  have hBridge46 : q11EdgeS001G022082E0AtanPositive.hi = N3.frac (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e633ecfad8bcd815
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082E0AtanShifted.hi) = q11EdgeS001G022082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082E0AtanShifted.lo) = q11EdgeS001G022082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082E0AtanValue_exact : atanI q11EdgeS001G022082E0AtanArgument = q11EdgeS001G022082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082E0AtanArgument q11EdgeS001G022082E0AtanMagnitude q11EdgeS001G022082E0AtanPositive q11EdgeS001G022082E0AtanValue
    q11EdgeS001G022082E0AtanMagnitude_exact q11EdgeS001G022082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0AtanArgument = N3.frac (15997701589180918823) (730449887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (730449887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730449887499999999 rfl
  have hInt7 : (0 : Int) * 730449887500000000 ≤ (15997701589180918823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15997701589180918823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082E0AtanPositive.lo = N3.frac (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d669791bd2b242b
  have hBridge10 : q11EdgeS001G022082E0AtanPositive.hi = N3.frac (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e633ecfad8bcd815
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676940324887 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1090010759322835702851525511396779531267837385547585238996083843141406201634249814088684125476159497889801431503332204786739932670992706122474609301330212800112748749737951232 rfl
  have hInt13 : (4497717774191458554764955869729073198998896126678987318428608664311281208482925493470678986756275700471401766172774071815996899904890135101778203599609587327972286833392093057 : Int) * 1099511627776 < ((1676940324887 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1858986839330798507843357086475204544964135433732611829849413350376400735546721492405653900700247557287432382227186663185463893751195444479269061203938625599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G022082E0AtanPositive.lo) = N3.frac (1676940324887) 1099511627776 := root129_rdn_cert (1676940324887 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676940324889 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1090012645733794074606687923100611107843468221269854643143935717723730622162588625821992251443536047008427796081195598223006124299031803720885867660641298105878453218101428223 rfl
  have hInt17 : (4497717774194140654172153210301138753632319703251380316174348282781272526851573238842487282976961694440332712534112955412822573664019693793535166441983196682430399411992655999 : Int) * 1099511627776 ≤ (1676940324889 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1858984952919840136088194674771372968388504598010342425701561475794076315018382680672345774732871008168806017649323269749197702123156346880857802844627540294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G022082E0AtanPositive.hi) = N3.frac (1676940324889) 1099511627776 := root129_rup_cert (1676940324889 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082E0AtanValue.lo = N3.frac (1676940324887) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082E0AtanValue.hi = N3.frac (1676940324889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676940324887 : Int) * 1099511627776 = (1676940324887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082E0AtanPositive.lo) = q11EdgeS001G022082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676940324889 : Int) * 1099511627776 = (1676940324889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082E0AtanPositive.hi) = q11EdgeS001G022082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082E0 : EV := ⟨⟨((-35388301973 : Rat) / 274877906944), ((-141553207611 : Rat) / 1099511627776)⟩, ⟨((1927951164573 : Rat) / 2199023255552), ((963975582403 : Rat) / 1099511627776)⟩, ⟨((1676940324887 : Rat) / 1099511627776), ((1676940324889 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082E0AtU_exact : edge q11EdgeS001G022082E0U q11EdgeS001G022082Y = q11EdgeS001G022082E0 := by
  refine q11Edge082_exact q11EdgeS001G022082E0U q11EdgeS001G022082Y q11EdgeS001G022082E0LogArgument q11EdgeS001G022082E0AtanArgument q11EdgeS001G022082E0LogValue q11EdgeS001G022082E0AtanValue q11EdgeS001G022082E0
    q11EdgeS001G022082E0LogArgument_exact q11EdgeS001G022082E0AtanArgument_exact q11EdgeS001G022082E0LogValue_exact q11EdgeS001G022082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082E0U = N3.frac (751891974691503184681) (313219209776942845000) := rfl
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
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (751891974691503184681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751891974691503184681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082E0LogValue.lo = N3.frac (1927951164573) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082E0LogValue.hi = N3.frac (963975582403) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1927951164573 : Int) * (2199023255552 : Int) = (1927951164573 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) = N3.frac (1927951164573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (963975582403 : Int) * (1099511627776 : Int) = (963975582403 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) = N3.frac (963975582403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082E0AtanValue.lo = N3.frac (1676940324887) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082E0AtanValue.hi = N3.frac (1676940324889) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1927951164573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271072090979 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) - (1 : Rat)) = N3.frac (-271072090979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751891974691503184681 : Int) * (-271072090979 : Int) * (688776326385117682757732925440000 : Int) = (-203816929769955116736116271092699 : Int) * 313219209776942845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) - (1 : Rat))) = N3.frac (-203816929769955116736116271092699) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1676940324887 : Int) * (2152426019953492758617915392 : Int) = (359820506049514763812421875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.lo) = N3.frac (359820506049514763812421875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688776326385117682757732925440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203816929769955116736116271092699 : Int) * 2152426019953492758617915392 + (359820506049514763812421875 : Int) * 688776326385117682757732925440000) * (688776326385117682757732925440000 : Int) = (-88674367834110392316141271092699 : Int) * 688776326385117682757732925440000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.lo)) = N3.frac (-88674367834110392316141271092699) (688776326385117682757732925440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((963975582403 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135536045373 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135536045373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751891974691503184681 : Int) * (-135536045373 : Int) * (344388163192558841378866462720000 : Int) = (-101908464797382143316498014531013 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) - (1 : Rat))) = N3.frac (-101908464797382143316498014531013) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1676940324889 : Int) * (2152426019953492758617915392 : Int) = (359820506049943903121328125 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.hi) = N3.frac (359820506049943903121328125) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101908464797382143316498014531013 : Int) * 2152426019953492758617915392 + (359820506049943903121328125 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-44337183829391118817085514531013 : Int) * 344388163192558841378866462720000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.hi)) = N3.frac (-44337183829391118817085514531013) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688776326385117682757732925440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-141553207892 : Int) * 688776326385117682757732925440000 ≤ (-88674367834110392316141271092699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590115209892220887114483893272576 rfl
  have hInt80 : (-88674367834110392316141271092699 : Int) * 1099511627776 < ((-141553207892 : Int)+1) * 688776326385117682757732925440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98661116492896795643249032167423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.lo))) = N3.frac (-141553207892) 1099511627776 := root129_rdn_cert (-141553207892 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-141553207611 : Int)-1) * 344388163192558841378866462720000 < (-44337183829391118817085514531013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254044285697343064443613360422911 rfl
  have hInt84 : (-44337183829391118817085514531013 : Int) * 1099511627776 ≤ (-141553207611 : Int) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90343877495215776935253102297088 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.hi))) = N3.frac (-141553207611) 1099511627776 := root129_rup_cert (-141553207611 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082E0.g.lo = N3.frac (-35388301973) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-141553207892 : Int) * 274877906944 = (-35388301973 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.lo))) = q11EdgeS001G022082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082E0.g.hi = N3.frac (-141553207611) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-141553207611 : Int) * 1099511627776 = (-141553207611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082E0AtanValue.hi))) = q11EdgeS001G022082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082E0.l.lo = N3.frac (1927951164573) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1927951164573 : Int) * 2199023255552 = (1927951164573 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.lo) = q11EdgeS001G022082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082E0.l.hi = N3.frac (963975582403) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (963975582403 : Int) * 1099511627776 = (963975582403 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082E0LogValue.hi) = q11EdgeS001G022082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082E0.a.lo = N3.frac (1676940324887) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676940324887 : Int) * 1099511627776 = (1676940324887 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082E0AtanValue.lo = q11EdgeS001G022082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082E0.a.hi = N3.frac (1676940324889) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676940324889 : Int) * 1099511627776 = (1676940324889 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082E0AtanValue.hi = q11EdgeS001G022082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082E0_exact : edge (q11EdgeS001G022082X) q11EdgeS001G022082Y = q11EdgeS001G022082E0 := by
  rw [q11EdgeS001G022082E0U_exact]
  exact q11EdgeS001G022082E0AtU_exact

end Li2Lean.P0.Q11Data
end
